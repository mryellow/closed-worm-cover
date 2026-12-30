// Curves with a centre, all centred, as support functions on N directions of a half turn: the least hull over turns and flips by grid steps.
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std;
static double area(const double*h,int N,double c2,double is){double s=h[0]*(h[1]+h[N-1]-c2*h[0])+h[N-1]*(h[0]+h[N-2]-c2*h[N-1]);for(int i=1;i<N-1;i++)s+=h[i]*(h[i+1]+h[i-1]-c2*h[i]);return s*is;}
// H: n rows of N*M, the turns being by 1/M of a grid step. Row 0 is held still. Returns the least area, its hull in out and its places in pos. top: the areas of the best few different ends.
extern "C" double arrange(int n,int N,int M,const double*H,double secs,int thr,unsigned seed,double*out,int*pos,long*starts){
 int F=N*M; double d=acos(-1)/N,c2=2*cos(d),is=1/sin(d); vector<double> W((size_t)n*2*F*N); // all turned and flipped copies
 for(int k=0;k<n;k++)for(int f=0;f<2;f++)for(int t=0;t<F;t++)for(int i=0;i<N;i++){int j=((i*M-t)%F+F)%F;if(f)j=(F-j)%F;W[(((size_t)k*2+f)*F+t)*N+i]=H[k*F+j];}
 double best=1e9; mutex mu; atomic<long> cnt{0}; auto t0=chrono::steady_clock::now(); vector<thread> T;
 for(int th=0;th<thr;th++)T.emplace_back([&,th]{ mt19937_64 g(seed*7919ull+th); vector<double> cur(N),q(N),bh(N); vector<int> p(n),bp(n); double ba=1e9;
  auto row=[&](int k,int a){return &W[((size_t)k*2*F+a)*N];};
  auto opt=[&](int k,const vector<double>&base){double m=1e9;int a=0;for(int s=0;s<2*F;s++){const double*w=row(k,s);for(int i=0;i<N;i++)q[i]=max(base[i],w[i]);double x=area(q.data(),N,c2,is);if(x<m){m=x;a=s;}}p[k]=a;return m;};
  auto sweep=[&](double f){for(int s=0;s<30;s++){double f0=f;for(int k=1;k<n;k++){fill(cur.begin(),cur.end(),0);for(int j=0;j<n;j++)if(j!=k){const double*w=row(j,p[j]);for(int i=0;i<N;i++)cur[i]=max(cur[i],w[i]);}f=opt(k,cur);}if(f>f0-1e-12)break;}return f;};
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){ cnt++; double f=0;
   if(ba<1e8&&g()%3){p=bp;int m=1+g()%3;while(m--)if(n>1)p[1+g()%(n-1)]=g()%(2*F);f=sweep(1e9);}
   else{vector<int> o(n-1);iota(o.begin(),o.end(),1);shuffle(o.begin(),o.end(),g);p[0]=0;vector<double> b(row(0,0),row(0,0)+N);int first=1;for(int k:o){if(first&&g()%2)p[k]=g()%(2*F);else opt(k,b);first=0;const double*w=row(k,p[k]);for(int i=0;i<N;i++)b[i]=max(b[i],w[i]);}f=sweep(1e9);}
   if(f<ba){ba=f;bp=p;} }
  lock_guard<mutex> l(mu); if(ba<best){best=ba;copy(bp.begin(),bp.end(),pos);fill(out,out+N,0);for(int k=0;k<n;k++){const double*w=row(k,bp[k]);for(int i=0;i<N;i++)out[i]=max(out[i],w[i]);}} });
 for(auto&t:T)t.join(); *starts=cnt; return best;}
// The same places improved on a finer grid: random small moves of one to three curves, each followed by a descent by small steps.
extern "C" double polish(int n,int N,int M,const double*H,double secs,int thr,unsigned seed,const int*pos,const int*flip,double*out,int*bestpos){
 int F=N*M; double d=acos(-1)/N,c2=2*cos(d),is=1/sin(d),best=1e9; mutex mu; auto t0=chrono::steady_clock::now(); vector<thread> T;
 for(int th=0;th<thr;th++)T.emplace_back([&,th]{ mt19937_64 g(seed*104729ull+th); vector<double> R((size_t)n*N),q(N),o(N); vector<int> p(pos,pos+n),b=p;
  auto load=[&](int k){for(int i=0;i<N;i++){int j=((i*M-p[k])%F+F)%F;if(flip[k])j=(F-j)%F;R[k*N+i]=H[k*F+j];}};
  auto val=[&]{fill(q.begin(),q.end(),0);for(int k=0;k<n;k++)for(int i=0;i<N;i++)q[i]=max(q[i],R[k*N+i]);return area(q.data(),N,c2,is);};
  for(int k=0;k<n;k++)load(k); double bf=val();
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){ p=b; int w=1<<(g()%7),m=1+g()%4; while(m--)p[1+g()%(n-1)]+=(int)(g()%(2*w+1))-w; for(int k=1;k<n;k++)load(k); double f=val();
   for(int s=w;s;s/=2)for(int k=1;k<n;k++)for(int e:{s,-s}){p[k]+=e;load(k);double x=val();if(x<f-1e-14){f=x;break;}p[k]-=e;load(k);}
   if(f<bf-1e-14){bf=f;b=p;} }
  p=b;for(int k=0;k<n;k++)load(k);val(); lock_guard<mutex> l(mu); if(bf<best){best=bf;copy(q.begin(),q.end(),out);copy(b.begin(),b.end(),bestpos);} });
 for(auto&t:T)t.join(); return best;}

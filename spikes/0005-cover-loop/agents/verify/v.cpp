// Independent attack on a "cover for closed curves of length 1".
// K (perimeter 1) at rotation th fits at scale s  <=>  exists t: s*h_K(dir_i-th)+n_i.t<=b_i for all cover edges i.
// LP duality: 1/s(th) = max over positively spanning normal subsets T of sum mu_{T,i} h_K(dir_i-th).
// Between K-edge/cover-edge alignments each term is a sinusoid, so the min over th is found EXACTLY (no angle grid).
#include <bits/stdc++.h>
using namespace std;
typedef double D; struct P{D x,y;}; typedef vector<P> Poly;
static const D PI=acos(-1.0);
static D cr(P a,P b,P c){return (b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x);}
Poly hull(Poly p){ sort(p.begin(),p.end(),[](P a,P b){return a.x<b.x||(a.x==b.x&&a.y<b.y);});
  Poly u; for(auto q:p) if(u.empty()||hypot(q.x-u.back().x,q.y-u.back().y)>1e-12)u.push_back(q); p=u;
  int n=p.size(); if(n<3)return p; Poly h(2*n); int k=0;
  for(int i=0;i<n;i++){while(k>=2&&cr(h[k-2],h[k-1],p[i])<=1e-15)k--;h[k++]=p[i];}
  for(int i=n-2,t=k+1;i>=0;i--){while(k>=t&&cr(h[k-2],h[k-1],p[i])<=1e-15)k--;h[k++]=p[i];}
  h.resize(k-1); return h;}
D per(const Poly&p){D s=0;int n=p.size();for(int i=0;i<n;i++){P a=p[i],b=p[(i+1)%n];s+=hypot(a.x-b.x,a.y-b.y);}return s;}
D area(const Poly&p){D s=0;int n=p.size();for(int i=0;i<n;i++){P a=p[i],b=p[(i+1)%n];s+=a.x*b.y-a.y*b.x;}return s/2;}
Poly norm1(Poly p){p=hull(p);D l=per(p);P c{0,0};for(auto&q:p){c.x+=q.x/p.size();c.y+=q.y/p.size();}for(auto&q:p){q.x=(q.x-c.x)/l;q.y=(q.y-c.y)/l;}return p;}
int FAULT=0;
struct Cover{Poly v;int n;vector<P> nm;vector<D> b; struct T{int k;int i[3];D m[3];}; vector<T> ts;
 Cover(Poly q){v=hull(q);n=v.size();P c{0,0};for(auto&a:v){c.x+=a.x/n;c.y+=a.y/n;}for(auto&a:v){a.x-=c.x;a.y-=c.y;}
  for(int i=0;i<n;i++){P a=v[i],e=v[(i+1)%n];D l=hypot(e.x-a.x,e.y-a.y);P m{(e.y-a.y)/l,-(e.x-a.x)/l};nm.push_back(m);b.push_back(m.x*a.x+m.y*a.y);}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ D c2=nm[i].x*nm[j].y-nm[i].y*nm[j].x,d=nm[i].x*nm[j].x+nm[i].y*nm[j].y;
    if(fabs(c2)<1e-9&&d<0){D s=b[i]+b[j];ts.push_back({2,{i,j,0},{1/s,1/s,0}});}
    for(int k=j+1;k<n;k++){auto X=[&](int a,int e){return nm[a].x*nm[e].y-nm[a].y*nm[e].x;};
      D a=X(j,k),e=X(k,i),f=X(i,j); if(a<0&&e<0&&f<0){a=-a;e=-e;f=-f;} if(a>1e-9&&e>1e-9&&f>1e-9){D s=a*b[i]+e*b[j]+f*b[k];ts.push_back({3,{i,j,k},{a/s,e/s,f/s}});}}}
  if(FAULT==1)ts.pop_back(); // planted fault: one binding subset forgotten
  if(FAULT==2)b[0]*=1.0; }
};
struct Piece{int t;int sv[3];D A,B;};
struct Min{D th,val;int flip;Piece l,r;};
// all local minima over angle of 1/s for flip fl
void minima(const Cover&C,const Poly&K0,int fl,vector<Min>&out){
  Poly K=K0;int m=K.size(); if(fl)for(auto&q:K)q.y=-q.y; // vertex order reversed; handle edges via orientation-free normals
  D sg=fl?-1:1; vector<D> bp;bp.reserve(m*C.n+2);
  for(int j=0;j<m;j++){P a=K[j],e=K[(j+1)%m];D be=atan2(-sg*(e.x-a.x),sg*(e.y-a.y));
    for(int i=0;i<C.n;i++){D t=atan2(C.nm[i].y,C.nm[i].x)-be;t=fmod(t,2*PI);if(t<0)t+=2*PI;bp.push_back(t);}}
  sort(bp.begin(),bp.end()); vector<D> u;for(D t:bp)if(u.empty()||t-u.back()>1e-13)u.push_back(t); u.push_back(u[0]+2*PI);
  struct Ev{D th;Piece l,r;D val;}; vector<Ev> ev; Piece prev{},first{};bool have=false; int nT=C.ts.size(); vector<Piece> pc(nT);
  for(size_t q=0;q+1<u.size();q++){ D a=u[q],z=u[q+1],mid=(a+z)/2,c=cos(mid),s=sin(mid); int sv[24];D A[24],B[24];
    for(int i=0;i<C.n;i++){P n=C.nm[i];D best=-1e9;int bi=0;for(int k=0;k<m;k++){D aa=K[k].x*n.x+K[k].y*n.y,bb=K[k].x*n.y-K[k].y*n.x,vv=aa*c+bb*s;if(vv>best){best=vv;bi=k;A[i]=aa;B[i]=bb;}}sv[i]=bi;}
    for(int t=0;t<nT;t++){auto&T=C.ts[t];Piece&p=pc[t];p.t=t;p.A=p.B=0;for(int k=0;k<T.k;k++){p.sv[k]=sv[T.i[k]];p.A+=T.m[k]*A[T.i[k]];p.B+=T.m[k]*B[T.i[k]];}}
    // walk the upper envelope on [a,z]
    D x=a;int cur=0;{D cx=cos(x),sx=sin(x),bv=-1e9,bs=0;for(int t=0;t<nT;t++){D v=pc[t].A*cx+pc[t].B*sx,d=-pc[t].A*sx+pc[t].B*cx;if(v>bv+1e-14||(v>bv-1e-14&&d>bs)){bv=max(v,bv);bs=d;cur=t;}}
      if(have)ev.push_back({x,prev,pc[cur],pc[cur].A*cx+pc[cur].B*sx});else{first=pc[cur];have=true;}}
    for(int it=0;it<60;it++){D nx=z;int nt=-1;for(int t=0;t<nT;t++)if(t!=cur){D dA=pc[t].A-pc[cur].A,dB=pc[t].B-pc[cur].B;D R=hypot(dA,dB);if(R<1e-15)continue;
        // d(th)=R cos(th-ph) rises through 0 at th=ph-pi/2
        D r=atan2(dB,dA)-PI/2; r+=2*PI*ceil((x-r)/(2*PI)-1e-15); if(r<x+1e-14){ if(r<x-1e-14)r+=2*PI; else {continue;} }
        if(r<nx){nx=r;nt=t;}}
      if(nt<0)break; ev.push_back({nx,pc[cur],pc[nt],pc[cur].A*cos(nx)+pc[cur].B*sin(nx)});cur=nt;x=nx;}
    prev=pc[cur]; }
  ev.push_back({u[0],prev,first,first.A*cos(u[0])+first.B*sin(u[0])});
  for(auto&e:ev){D c=cos(e.th),s=sin(e.th);D dl=-e.l.A*s+e.l.B*c,dr=-e.r.A*s+e.r.B*c;if(dl<=1e-12&&dr>=-1e-12)out.push_back({e.th,e.val,fl,e.l,e.r});}
}
D G(const Cover&C,const Poly&K,vector<Min>*ms=0){vector<Min> v;minima(C,K,0,v);minima(C,K,1,v);D g=1e9;for(auto&m:v)g=min(g,m.val);if(ms)*ms=v;return g;}
D scale(const Cover&C,const Poly&K){return 1/G(C,norm1(K));}
// ---------- second, unrelated evaluation: bisection on s, clipping the shift region, angle grid + golden refinement
D sAt(const Poly&cv,const Poly&K,D th,int fl,P*tb=0){ int n=cv.size();D c=cos(th),s=sin(th);vector<D> h(n),b(n);vector<P> nm(n);
  for(int i=0;i<n;i++){P a=cv[i],e=cv[(i+1)%n];D l=hypot(e.x-a.x,e.y-a.y);nm[i]={(e.y-a.y)/l,-(e.x-a.x)/l};b[i]=nm[i].x*a.x+nm[i].y*a.y;h[i]=-1e9;for(auto q:K){if(fl)q.y=-q.y;P r{c*q.x-s*q.y,s*q.x+c*q.y};h[i]=max(h[i],r.x*nm[i].x+r.y*nm[i].y);}}
  D lo=0,hi=3;for(int it=0;it<46;it++){D sc=(lo+hi)/2;Poly r{{-2,-2},{2,-2},{2,2},{-2,2}};
    for(int i=0;i<n&&!r.empty();i++){Poly o;D rhs=b[i]-sc*h[i];for(size_t k=0;k<r.size();k++){P a=r[k],e=r[(k+1)%r.size()];D da=rhs-nm[i].x*a.x-nm[i].y*a.y,de=rhs-nm[i].x*e.x-nm[i].y*e.y;if(da>=0)o.push_back(a);if((da>=0)!=(de>=0)){D t=da/(da-de);o.push_back({a.x+t*(e.x-a.x),a.y+t*(e.y-a.y)});}}r=o;}
    if(r.empty())hi=sc;else{lo=sc;if(tb)*tb=r[0];}}
  return lo;}
D slow(const Poly&cv,const Poly&K,int N,D*bth=0,int*bf=0){D best=0;for(int f=0;f<2;f++){vector<D> v(N);for(int i=0;i<N;i++)v[i]=sAt(cv,K,2*PI*i/N,f);
   D mx=*max_element(v.begin(),v.end());for(int i=0;i<N;i++)if(v[i]>=v[(i+1)%N]&&v[i]>=v[(i+N-1)%N]&&v[i]>mx-0.05){D a=2*PI*(i-1)/N,b=2*PI*(i+1)/N;for(int k=0;k<60;k++){D x=a+(b-a)*0.382,y=a+(b-a)*0.618;if(sAt(cv,K,x,f)<sAt(cv,K,y,f))a=x;else b=y;}D s=sAt(cv,K,(a+b)/2,f);if(s>best){best=s;if(bth)*bth=(a+b)/2;if(bf)*bf=f;}}}return best;}
// ---------- small dense simplex: max w, rows A x<=b (b>=0), x>=0
bool simplex(vector<vector<D>>&T,int m,int n,vector<int>&bas){ for(int it=0;it<600;it++){int e=-1;D bst=1e-11;for(int j=0;j<n;j++)if(T[m][j]>bst){bst=T[m][j];e=j;}if(e<0)return true;int l=-1;D br=1e300;for(int i=0;i<m;i++)if(T[i][e]>1e-10){D r=T[i][n]/T[i][e];if(r<br-1e-16||(r<br+1e-16&&l>=0&&T[i][e]>T[l][e])){br=r;l=i;}}if(l<0)return false;
   // dictionary form pivot: column e replaced by slack of row l
   D p=T[l][e];for(int j=0;j<=n;j++)if(j!=e)T[l][j]/=p;T[l][e]=1/p;for(int i=0;i<=m;i++)if(i!=l){D f=T[i][e];if(f==0)continue;for(int j=0;j<=n;j++)if(j!=e)T[i][j]-=f*T[l][j];T[i][e]=-f/p;}swap(bas[l],bas[m+e]);}return true;}
D optimise(const Cover&C,Poly&K,D dl,int maxit){ K=norm1(K);vector<Min> ms;D g=G(C,K,&ms);
  for(int it=0;it<maxit&&dl>1e-10;it++){ int m=K.size(),nv=2*m; vector<Min> ac;for(auto&q:ms)if(q.val<g+8*dl+1e-9)ac.push_back(q);sort(ac.begin(),ac.end(),[](const Min&a,const Min&b){return a.val<b.val;});if(ac.size()>120)ac.resize(120);
    int R=ac.size()+1+nv,N=2*nv+1;vector<vector<D>> T(R+1,vector<D>(N+1,0));
    for(size_t r=0;r<ac.size();r++){auto&q=ac[r];vector<D> g2(nv,0);D c=cos(q.th),s=sin(q.th);D dl_=-q.l.A*s+q.l.B*c,dr=-q.r.A*s+q.r.B*c;D wl=(dr-dl_)>1e-13?dr/(dr-dl_):.5;wl=min(1.0,max(0.0,wl));
      for(int z=0;z<2;z++){auto&p=z?q.r:q.l;D w=z?1-wl:wl;auto&TT=C.ts[p.t];for(int k=0;k<TT.k;k++){P n=C.nm[TT.i[k]];D gx=c*n.x+s*n.y,gy=c*n.y-s*n.x;if(q.flip)gy=-gy;g2[2*p.sv[k]]+=w*TT.m[k]*gx;g2[2*p.sv[k]+1]+=w*TT.m[k]*gy;}}
      for(int j=0;j<nv;j++){T[r][j]=-g2[j];T[r][nv+j]=g2[j];}T[r][2*nv]=1;T[r][N]=max(0.0,q.val-g);}
    int r=ac.size();for(int j=0;j<m;j++){P a=K[(j+m-1)%m],b=K[j],c=K[(j+1)%m];D l1=hypot(b.x-a.x,b.y-a.y),l2=hypot(b.x-c.x,b.y-c.y);D gx=(b.x-a.x)/l1+(b.x-c.x)/l2,gy=(b.y-a.y)/l1+(b.y-c.y)/l2;T[r][2*j]=gx;T[r][2*j+1]=gy;T[r][nv+2*j]=-gx;T[r][nv+2*j+1]=-gy;}
    for(int j=0;j<nv;j++){T[r+1+j][j]=1;T[r+1+j][nv+j]=1;T[r+1+j][N]=dl;}
    T[R][2*nv]=1;vector<int> bas(R+N);for(int i=0;i<R;i++)bas[i]=N+i;for(int j=0;j<N;j++)bas[R+j]=j;
    if(!simplex(T,R,N,bas)){dl*=.4;continue;}
    vector<D> x(N,0);for(int i=0;i<R;i++)if(bas[i]<N)x[bas[i]]=T[i][N];
    D pred=x[2*nv];if(pred<1e-13)break;Poly Q=K;for(int j=0;j<m;j++){Q[j].x+=x[2*j]-x[nv+2*j];Q[j].y+=x[2*j+1]-x[nv+2*j+1];}Q=norm1(Q);if(Q.size()<2){dl*=.4;continue;}
    vector<Min> m2;D g2=G(C,Q,&m2);if(g2>g+0.05*pred){if(g2>g+.6*pred)dl=min(dl*2,.05);K=Q;g=g2;ms=m2;}else dl*=.35;}
  return g;}
typedef mt19937_64 Rng;D U(Rng&r){return uniform_real_distribution<D>(0,1)(r);}D Nn(Rng&r){return normal_distribution<D>()(r);}
Poly bump(const Poly&K,Rng&r,D e){Poly Q;int m=K.size();for(int i=0;i<m;i++){P a=K[i],b=K[(i+1)%m];Q.push_back(a);D l=hypot(b.x-a.x,b.y-a.y);if(l>.02&&U(r)<.7){D t=.2+.6*U(r),h=e*U(r)*l;Q.push_back({a.x+t*(b.x-a.x)+h*(b.y-a.y)/l,a.y+t*(b.y-a.y)-h*(b.x-a.x)/l});}}return norm1(Q);}
Poly rot(Poly p,D t){for(auto&q:p){D x=q.x*cos(t)-q.y*sin(t),y=q.x*sin(t)+q.y*cos(t);q={x,y};}return p;}
const char*FN[]={"random","triangle","rect","kite","thin-tri","D-shape","stadium","reuleaux","circleish","ellipse","trapezoid/par","jitter-regular"};
Poly seedp(int f,Rng&r){Poly p;switch(f){
 case 0:{int m=3+r()%14;D a=.2+.8*U(r);for(int i=0;i<m;i++)p.push_back({Nn(r),a*Nn(r)});if(r()%2){p.clear();for(int i=0;i<m;i++){D t=2*PI*U(r);p.push_back({cos(t),a*sin(t)});}}}break;
 case 1:p={{0,0},{1,0},{U(r)*1.2-.1,.05+U(r)}};break;
 case 2:{D w=U(r);p={{0,0},{1,0},{1,w+.001},{0,w+.001}};}break;
 case 3:{D a=U(r),h=U(r)+.01,k=U(r)+.01;p={{0,0},{a,-h*(r()%3?1:.0)-.001},{1,0},{a,k}};}break;
 case 4:p={{0,0},{1,0},{U(r),.002+.15*U(r)}};if(r()%2)p.push_back({U(r),-.1*U(r)});break;
 case 5:{int m=6+r()%10;D a=.4+1.2*U(r),c=r()%2?0:U(r)*.6;for(int i=0;i<=m;i++){D t=c+(PI-2*c)*i/m;p.push_back({cos(t),a*(sin(t)-sin(c))});}}break;
 case 6:{int m=3+r()%5;D l=2*U(r);for(int i=0;i<=m;i++){D t=PI*i/m-PI/2;p.push_back({l+cos(t),sin(t)});p.push_back({-l-cos(t),sin(t)});}}break;
 case 7:{int k=r()%3?3:5,m=2+r()%4;Poly v;for(int i=0;i<k;i++)v.push_back({cos(2*PI*i/k),sin(2*PI*i/k)});D rr=U(r)*.6;for(int i=0;i<k;i++){P c=v[i],a=v[(i+k/2)%k],b=v[(i+k/2+1)%k];D R=hypot(a.x-c.x,a.y-c.y)+rr;D t0=atan2(a.y-c.y,a.x-c.x),t1=atan2(b.y-c.y,b.x-c.x);if(t1<t0)t1+=2*PI;for(int j=0;j<=m;j++){D t=t0+(t1-t0)*j/m;p.push_back({c.x+R*cos(t),c.y+R*sin(t)});}}}break;
 case 8:{int m=8+r()%13;for(int i=0;i<m;i++){D t=2*PI*i/m,q=1+.03*Nn(r);p.push_back({q*cos(t),q*sin(t)});}}break;
 case 9:{int m=8+r()%9;D a=.05+.95*U(r);for(int i=0;i<m;i++){D t=2*PI*(i+.3*U(r))/m;p.push_back({cos(t),a*sin(t)});}}break;
 case 10:{D h=.05+U(r),a=U(r)-.3,b=a+U(r)*1.2+.02;p={{0,0},{1,0},{b,h},{a,h}};}break;
 case 11:{int k=3+r()%7;D a=.4+.6*U(r);for(int i=0;i<k;i++){D t=2*PI*i/k;p.push_back({cos(t)+.15*Nn(r),a*sin(t)+.15*Nn(r)});}}break;}
 return norm1(p);}
Poly circ(int m){Poly p;for(int i=0;i<m;i++)p.push_back({cos(2*PI*i/m),sin(2*PI*i/m)});return norm1(p);}
void show(const Poly&K){for(auto&q:K)printf(" %.8f,%.8f",q.x,q.y);puts("");}
Poly rd(const char*f){ifstream i(f);string s;i>>s>>s;Poly p;while(i>>s){size_t c=s.find(',');p.push_back({stod(s.substr(0,c)),stod(s.substr(c+1))});}return p;}
Poly named(string n){D W=sqrt(.25-1/PI/PI),H=1/PI,a=.1420171,b=.1481552,c=.0617141,d=c*b/a; // hexA: leg a along W ; hexB: leg a along H
 if(n=="rect")return{{0,0},{W,0},{W,H},{0,H}}; if(n=="hexB"||n=="hexBs")swap(a,b),swap(c,d);
 Poly p; if(n.substr(0,3)=="hex")p={{a,0},{W,0},{W,H-d},{W-c,H},{0,H},{0,b}};else p=rd(n.c_str()); if(n.size()==5&&n[4]=='s')for(auto&q:p){q.x*=.995;q.y*=.995;}return p;}
int main(int c,char**v){string mode=v[1];Cover C(named(v[2]));
 if(mode=="info"){printf("area %.8f n=%d subsets=%zu\n",area(C.v),C.n,C.ts.size());show(C.v);printf("segment %.7f circle(200) %.7f\n",scale(C,{{0,0},{1,0}}),scale(C,circ(200)));}
 if(mode=="check"){ // exact vs clipping/bisection scan
  if(c>4)FAULT=atoi(v[4]);Cover C2(named(v[2]));Rng r(5);int N=atoi(v[3]);D mx=0;int bad=0;for(int i=0;i<N;i++){Poly K=seedp(i%12,r);D a=scale(C2,K),b=slow(C2.v,K,720);mx=max(mx,fabs(a-b));if(fabs(a-b)>1e-6){bad++;if(bad<4)printf(" mismatch %s exact %.7f scan %.7f\n",FN[i%12],a,b);}}printf("check fault=%d: %d curves, max|diff| %.2e, mismatches>1e-6: %d\n",FAULT,N,mx,bad);}
 if(mode=="attack"){D secs=atof(v[3]);Rng r(atoi(v[4]));auto t0=chrono::steady_clock::now();int n=0;
  while(chrono::duration<D>(chrono::steady_clock::now()-t0).count()<secs){int f=n%12;Poly K=seedp(f,r);D g=optimise(C,K,.02,150);for(int e=0;e<4;e++){Poly Q=bump(K,r,e%2?.25:.05);D h=optimise(C,Q,e%2?.01:.003,120);if(h>g){g=h;K=Q;}}
   printf("%.9f %s %zu",1/g,FN[f],K.size());show(K);n++;}}
 if(mode=="many"){D secs=atof(v[3]);Rng r(atoi(v[4]));auto t0=chrono::steady_clock::now();while(chrono::duration<D>(chrono::steady_clock::now()-t0).count()<secs){ // smooth random support-function curves, 14-34 corners, optional k-fold symmetry
   int m=14+r()%21,k=1+r()%5;D a[7],b[7];for(int j=0;j<7;j++){a[j]=.25*Nn(r)/(1+j*j);b[j]=.25*Nn(r)/(1+j*j);}Poly K;for(int i=0;i<m;i++){D t=2*PI*(i+.5*U(r))/m,q=1;for(int j=1;j<7;j++)q+=a[j]*cos(k*j*t)+b[j]*sin(k*j*t);q=max(q,.1);K.push_back({q*cos(t),q*sin(t)});}K=norm1(K);
   D g=optimise(C,K,.01,100);for(int e=0;e<3;e++){Poly Q=bump(K,r,.1);D h=optimise(C,Q,.005,100);if(h>g){g=h;K=Q;}}printf("%.9f many%d %zu",1/g,k,K.size());show(K);}}
 if(mode=="es"){D secs=atof(v[3]);Rng r(atoi(v[4]));auto t0=chrono::steady_clock::now();int n=0;while(chrono::duration<D>(chrono::steady_clock::now()-t0).count()<secs){ // gradient-free (1+1) evolution, no use of optimise()
   int f=(n++)%12;Poly K=seedp(f,r);D g=G(C,K),z=.03;for(int e=0;e<12000&&z>1e-7;e++){Poly Q=K;if(U(r)<.03&&K.size()<16)Q=bump(K,r,.1);else if(U(r)<.5){auto&q=Q[r()%Q.size()];q.x+=z*Nn(r);q.y+=z*Nn(r);}else for(auto&q:Q){q.x+=z*Nn(r)*.5;q.y+=z*Nn(r)*.5;}Q=norm1(Q);D h=G(C,Q);if(h>g){g=h;K=Q;z*=1.6;}else z*=.965;if(z<1e-6&&e<9000)z=.01*U(r);}printf("%.9f es-%s %zu",1/g,FN[f],K.size());show(K);}}
 if(mode=="polish"){ // stdin: lines of "scale fam n pts"; heavy bump polishing + random perturbation, then slow check
  string line;Rng r(77);while(getline(cin,line)){stringstream s(line);string t;s>>t>>t>>t;Poly K;while(s>>t){size_t q=t.find(',');K.push_back({stod(t.substr(0,q)),stod(t.substr(q+1))});}K=norm1(K);D g=G(C,K),g0=g;
   for(int e=0;e<atoi(v[3]);e++){Poly Q=K;if(e%3)Q=bump(K,r,pow(10,-3*U(r)));else{D z=pow(10,-1-3*U(r));for(auto&q:Q){q.x+=z*Nn(r);q.y+=z*Nn(r);}}D h=optimise(C,Q,pow(10,-1.5-2*U(r)),200);if(h>g){g=h;K=Q;}}
   D th;int fl;D sl=slow(C.v,K,20000,&th,&fl);vector<Min> ms;G(C,K,&ms);printf("before %.9f after %.9f scan20000 %.9f width/diam",1/g0,1/g,sl);D dm=0;for(auto a:K)for(auto b:K)dm=max(dm,hypot(a.x-b.x,a.y-b.y));D wd=9;for(int i=0;i<3600;i++){D a=PI*i/3600,lo=9,hi=-9;for(auto q:K){D z=q.x*cos(a)+q.y*sin(a);lo=min(lo,z);hi=max(hi,z);}wd=min(wd,hi-lo);}printf(" %.5f %.5f area %.5f\n  tied placements:",wd,dm,area(K));for(auto&q:ms)if(q.val<g+1e-6)printf(" %s%.3f",q.flip?"F":"",q.th*180/PI);printf("\n  pts");show(K);}}
}

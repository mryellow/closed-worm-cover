// Shortest curves with a centre that escape S. For a fixed choice of a direction of S at each turn: min 4 sum a, a >= 0, h_K >= S there.
// Its dual, max sum y with sum y_t col_t <= 4, starts at y = 0. Simplex with a dense inverse; every turn is priced at every step.
#include <bits/stdc++.h>
#include <thread>
using namespace std; typedef vector<double> V;
struct E{ int N,X,Q,F; V C; E(int N,int X,int Q):N(N),X(X),Q(Q),F(N*X),C((size_t)N*X*Q){for(int i=0;i<F;i++)for(int k=0;k<Q;k++)C[(size_t)i*Q+k]=fabs(cos(acos(-1)*((double)i/F-(double)k/Q)));}
 int at(int t,int j)const{return t<F?((j*X-t)%F+F)%F:((t-F-j*X)%F+F)%F;}
 void h(const V&a,V&o)const{for(int i=0;i<F;i++){double s=0;const double*c=&C[(size_t)i*Q];for(int k=0;k<Q;k++)s+=c[k]*a[k];o[i]=s;}}
 // best direction at each turn, and the least of the best values
 double pick(const V&a,const double*S,vector<int>&J)const{V o(F);h(a,o);double m=1e9;for(int t=0;t<2*F;t++){double b=-1;for(int j=0;j<N;j++){double v=o[at(t,j)]/S[j];if(v>b){b=v;J[t]=j;}}m=min(m,b);}return m;}
 bool lp(const double*S,const vector<int>&J,V&a,mt19937_64&g)const{ V B((size_t)Q*Q),x(Q),o(F),u(Q),c(Q); for(int i=0;i<Q;i++){B[i*Q+i]=1;x[i]=4*(1+1e-6*(g()%1000)/1000.);} vector<int> ix(2*F);for(int t=0;t<2*F;t++)ix[t]=at(t,J[t]);
  for(int it=0;it<3000;it++){ fill(a.begin(),a.end(),0);for(int i=0;i<Q;i++)if(c[i])for(int k=0;k<Q;k++)a[k]+=B[i*Q+k]; h(a,o); double w=1e-7;int e=-1,sl=0; for(int t=0;t<2*F;t++){double q=1-o[ix[t]]/S[J[t]];if(q>w){w=q;e=t;}} for(int k=0;k<Q;k++)if(-a[k]>w){w=-a[k];e=k;sl=1;}
   if(e<0)return true; for(int i=0;i<Q;i++){double s=0;if(sl)s=B[i*Q+e];else{const double*r=&C[(size_t)ix[e]*Q];for(int k=0;k<Q;k++)s+=B[i*Q+k]*r[k];s/=S[J[e]];}u[i]=s;}
   int l=-1;double th=1e18;for(int i=0;i<Q;i++)if(u[i]>1e-9&&x[i]/u[i]<th){th=x[i]/u[i];l=i;} if(l<0)return false;
   for(int i=0;i<Q;i++)if(i!=l)x[i]=max(0.,x[i]-th*u[i]); x[l]=th;c[l]=sl?0:1; double p=1/u[l];for(int k=0;k<Q;k++)B[l*Q+k]*=p; for(int i=0;i<Q;i++)if(i!=l&&u[i]){double f=u[i];for(int k=0;k<Q;k++)B[i*Q+k]-=f*B[l*Q+k];} }
  return false;}
 double run(const double*S,V&a,mt19937_64&g)const{ vector<int> J(2*F); double last=9; V b=a; for(int it=0;it<60;it++){pick(b,S,J);V n(Q);if(!lp(S,J,n,g))break;for(double&v:n)v=max(0.,v);vector<int> J2(2*F);double m=pick(n,S,J2),s=0;for(double&v:n){v/=m;s+=4*v;}if(s<last){double d=last-s;last=s;a=b=n;if(d<2e-6)break;}else break;}return last;} };
// A: n rows of Q weights, the starts, replaced by the ends. L: the lengths.
extern "C" void escape(int N,int X,int Q,const double*S,int n,double*A,double*L,int thr,double secs,unsigned seed){ static E*e=0; if(!e||e->N!=N||e->X!=X||e->Q!=Q)e=new E(N,X,Q);
 atomic<int> nx{0};vector<thread> T;auto t0=chrono::steady_clock::now(); for(int th=0;th<thr;th++)T.emplace_back([&]{for(int i;(i=nx++)<n;){L[i]=9;if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>secs)continue;mt19937_64 g(seed*1000003ull+i);V a(A+i*Q,A+(i+1)*Q);L[i]=e->run(S,a,g);copy(a.begin(),a.end(),A+i*Q);}});for(auto&t:T)t.join();}

// Least hull of the disc, the segment and rectangles, with and without shifts, and the convexity of idea 1.
// shifts min STARTS SEED w1 w2 ..   |   shifts convex TRIALS SEED [fault]
// shifts lemma TRIALS SEED [fault]   |   shifts gain ANGLES SEED w1 w2 ..   what the shifts gain at fixed angles, by the centred area
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef vector<double> V; typedef pair<double,double> P;
const double pi=acos(-1),r=1/(2*pi); const int M=getenv("DISC")?atoi(getenv("DISC")):720; const long T0=time(0);
double X(P o,P a,P b){return (a.first-o.first)*(b.second-o.second)-(a.second-o.second)*(b.first-o.first);}
double hull(vector<P>&p){ sort(p.begin(),p.end()); int n=p.size(),k=0; vector<P> h(2*n);
 for(int i=0;i<n;i++){while(k>1&&X(h[k-2],h[k-1],p[i])<=0)k--;h[k++]=p[i];}
 for(int i=n-2,t=k+1;i>=0;i--){while(k>=t&&X(h[k-2],h[k-1],p[i])<=0)k--;h[k++]=p[i];}
 double a=0; for(int i=0;i+1<k;i++)a+=h[i].first*h[i+1].second-h[i].second*h[i+1].first; return a/2;}
vector<vector<P>> B; vector<P> D;
void init(V w){ B={{{.25,0},{-.25,0}}}; for(double x:w){double a=x/2,b=.25-a;B.push_back({{a,b},{-a,b},{-a,-b},{a,-b}});}
 D.clear(); double R=r*sqrt((2*pi/M)/sin(2*pi/M)); for(int i=0;i<M;i++)D.push_back({R*cos(2*pi*i/M),R*sin(2*pi*i/M)});} // disc's own area is exact
// z: angles of bodies 1.., then shifts of bodies 0.. (absent: centred)
thread_local V ANG; // when set, the angles are these and z holds shifts only
double area(const V&z0){ int n=B.size(); V z=z0; if(!ANG.empty()){z=ANG;z.insert(z.end(),z0.begin(),z0.end());} vector<P> p=D; bool sh=(int)z.size()>n-1;
 for(int b=0;b<n;b++){double t=b?z[b-1]:0,c=cos(t),s=sin(t),x=sh?z[n-1+2*b]:0,y=sh?z[n+2*b]:0;for(auto&v:B[b])p.push_back({x+c*v.first-s*v.second,y+s*v.first+c*v.second});}
 return hull(p);}
double bfgs(V&z,int it){ int n=z.size(); auto G=[&](const V&x){V g(n),y=x;for(int i=0;i<n;i++){double e=1e-7;y[i]=x[i]+e;double a=area(y);y[i]=x[i]-e;g[i]=(a-area(y))/(2*e);y[i]=x[i];}return g;};
 double f=area(z); V g=G(z); vector<V> H(n,V(n)); auto R=[&]{for(int i=0;i<n;i++)for(int j=0;j<n;j++)H[i][j]=i==j;}; R(); int bad=0;
 for(int k=0;k<it;k++){ V d(n); double s=0; for(int i=0;i<n;i++){for(int j=0;j<n;j++)d[i]-=H[i][j]*g[j];s+=d[i]*g[i];} if(s>=-1e-18){if(bad++)break;R();continue;}
  double lo=0,hi=1e9,t=1,ft=f; V x(n),gx; bool ok=false; for(int q=0;q<40;q++){for(int i=0;i<n;i++)x[i]=z[i]+t*d[i]; ft=area(x); if(ft>f+1e-4*t*s)hi=t; else{gx=G(x);double u=0;for(int i=0;i<n;i++)u+=gx[i]*d[i]; if(u<.5*s)lo=t; else{ok=true;break;}} t=hi<1e8?(lo+hi)/2:2*t;}
  if(!ok){if(bad++>2)break;R();continue;} V S(n),Y(n),HY(n);double sy=0,yh=0;for(int i=0;i<n;i++){S[i]=x[i]-z[i];Y[i]=gx[i]-g[i];sy+=S[i]*Y[i];}
  z=x;g=gx;double df=f-ft;f=ft; if(sy>1e-20){for(int i=0;i<n;i++){for(int j=0;j<n;j++)HY[i]+=H[i][j]*Y[j];yh+=HY[i]*Y[i];}for(int i=0;i<n;i++)for(int j=0;j<n;j++)H[i][j]+=(1+yh/sy)*S[i]*S[j]/sy-(HY[i]*S[j]+S[i]*HY[j])/sy;} if(df<1e-13&&bad++>3)break;}
 return f;}
int main(int c,char**v){ string m=v[1]; int N=atoi(v[2]); unsigned seed=atoi(v[3]);
 if(m=="min"){ V w; for(int i=4;i<c;i++)w.push_back(atof(v[i])); init(w); int n=B.size();
  for(int sh=0;sh<2;sh++){ int d=n-1+(sh?2*n:0); double best=1; V bz; map<long,int> cnt; mutex mu; atomic<int> next{0}; vector<thread> T;
   for(int t=0;t<4;t++)T.emplace_back([&]{ for(int i;(i=next++)<N;){ mt19937_64 g(seed*1000003ull+i+sh*77777777ull); uniform_real_distribution<double> u(-1,1); V z(d); for(int k=0;k<d;k++)z[k]=k<n-1?u(g)*pi/2:u(g)*.09; double f=bfgs(z,400); f=min(f,bfgs(z,200)); lock_guard<mutex> l(mu); cnt[lround(f*1e6)]++; if(f<best){best=f;bz=z;} }}); for(auto&t:T)t.join();
   printf("%s: least %.9f of %d starts at",sh?"with shifts":"centred",best,N); for(double x:bz)printf(" %.5f",x); printf("\n   lowest (1e-6: hits):"); int k=0; for(auto&e:cnt){if(k++>5)break;printf(" %ld:%d",e.first,e.second);} puts(""); } }
 else if(m=="lemma"){ bool fault=c>4; init({.1168,.1777,.25}); mt19937_64 g(seed); uniform_real_distribution<double> u(-1,1); int n=B.size(),used=0,pairs=0; double same=0,over=-1,most=0;
  for(int i=0;i<N;i++){ V a(n-1); for(double&x:a)x=u(g)*pi; V z=a; z.resize(n-1+2*n); double e=pow(10,-1-2*fabs(u(g))); for(int k=n-1;k<(int)z.size();k++)z[k]=u(g)*e;
   vector<array<double,3>> p; for(auto&d:D)p.push_back({d.first,d.second,-1}); for(int b=0;b<n;b++){double t=b?a[b-1]:0;for(auto&v:B[b])p.push_back({cos(t)*v.first-sin(t)*v.second,sin(t)*v.first+cos(t)*v.second,(double)b});}
   sort(p.begin(),p.end()); auto Y=[](auto&o,auto&a,auto&b){return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0]);}; vector<array<double,3>> h(2*p.size()); int k=0,q=p.size(); for(int j=0;j<q;j++){while(k>1&&Y(h[k-2],h[k-1],p[j])<=1e-13)k--;h[k++]=p[j];} for(int j=q-2,t=k+1;j>=0;j--){while(k>=t&&Y(h[k-2],h[k-1],p[j])<=1e-13)k--;h[k++]=p[j];} k--;
   double A0=0,S=0,A=0; bool ok=true; auto X2=[&](int b,int c){return b<0?0.:z[n-1+2*b+c];}; int wind=0; for(int j=0;j<k;j++){auto&P1=h[j],&P2=h[(j+1)%k];int b=P1[2],d=P2[2];A0+=(P1[0]*P2[1]-P1[1]*P2[0])/2;double w=X2(b,0)*X2(d,1)-X2(b,1)*X2(d,0);S+=(fault&&w<0?-w:w)/2;if(b>=0&&d>=0&&b!=d)pairs++;double x=P1[0]+X2(b,0),y=P1[1]+X2(b,1),x2=P2[0]+X2(d,0),y2=P2[1]+X2(d,1);A+=(x*y2-y*x2)/2;if(x*y2-y*x2<=0)ok=false;wind+=y<0&&y2>=0;} if(!ok||wind!=1)continue;
   used++; same=max(same,fabs(A-A0-S)); over=max(over,A0+S-area(z)); most=max(most,fabs(S)); }
  printf("%d of %d compared, %d pairs of different bodies: greatest |followed - (A0+sum)| %.2g, greatest (A0+sum) - hull %.2g, greatest |sum| %.2g\n",used,N,pairs,same,over,most); }
 else if(m=="gain"){ V w; for(int i=4;i<c;i++)w.push_back(atof(v[i])); init(w); int n=B.size(); map<int,array<double,4>> tab; mutex mu; atomic<int> nx{0}; vector<thread> T; for(int t=0;t<3;t++)T.emplace_back([&]{for(int i;(i=nx++)<N&&time(0)-T0<35;){mt19937_64 g(seed*1000003ull+i);uniform_real_distribution<double> u(-1,1);V a(n-1);double A0=1;for(int q=0;q<400;q++){V b(n-1);for(double&x:b)x=u(g)*pi/2;double f=area(b);if(f<A0){A0=f;a=b;}if(A0<.1024+.004*(i%5)/4)break;}
   ANG=a; double f=1; for(int q=0;q<4;q++){V z(2*n);for(double&x:z)x=u(g)*.05*(q>0);f=min(f,bfgs(z,60));} ANG.clear(); lock_guard<mutex> l(mu); auto&e=tab[(int)floor(A0*2000)]; e[0]++;e[1]+=A0-f;e[2]=max(e[2],A0-f);e[3]=e[3]?min(e[3],f):f;}}); for(auto&t:T)t.join(); puts("centred area, places, mean gain, greatest gain, least hull with shifts"); for(auto&e:tab)printf("%.4f..%.4f %5.0f %.6f %.6f %.6f\n",e.first/2000.,(e.first+1)/2000.,e.second[0],e.second[1]/e.second[0],e.second[2],e.second[3]); }
 else { bool fault=c>4; init({.1168,.1777,.25}); mt19937_64 g(seed); uniform_real_distribution<double> u(-1,1); int n=B.size(); double worst=1,even=0; int cmp=0; 
  for(int i=0;i<N;i++){ V a(n-1+2*n); for(int k=0;k<n-1;k++)a[k]=u(g)*pi; for(size_t k=n-1;k<a.size();k++)a[k]=u(g)*.1; double q=u(g)*pi,e=.1*fabs(u(g))+.001; V l=a,h=a; for(int b=0;b<n;b++){double s=u(g)*e,Q=fault?u(g)*pi:q; l[n-1+2*b]-=s*cos(Q);h[n-1+2*b]+=s*cos(Q);l[n+2*b]-=s*sin(Q);h[n+2*b]+=s*sin(Q);} worst=min(worst,(area(l)+area(h))/2-area(a)); V o=a; for(size_t k=n-1;k<o.size();k++)o[k]=-o[k]; even=max(even,fabs(area(o)-area(a))); cmp++; }
  printf("%d compared: least (mean of ends - middle) %.3g, greatest difference under a change of sign %.3g\n",cmp,worst,even); } }

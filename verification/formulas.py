"""The formulas of docs/0001 §4 and §5, written from its text alone, against the polygon itself.

formulas.py [second|third|centre] [seed]   a named fault is planted, and has to show:
  second  the second-order terms are left out        third  the rests are left out
  centre  the products are tested only at the centre of the box
Floating point, random boxes and lists: evidence, not proof."""
import sys
from math import *
from random import *
fault=sys.argv[1] if len(sys.argv)>1 else ''; seed(int(sys.argv[2]) if len(sys.argv)>2 else 1); r=1/(2*pi)
X=lambda a,b:a[0]*b[1]-a[1]*b[0]; dot=lambda a,b:a[0]*b[0]+a[1]*b[1]; N=lambda a:hypot(*a)
add=lambda a,b:(a[0]+b[0],a[1]+b[1]); sub=lambda a,b:(a[0]-b[0],a[1]-b[1]); rot=lambda f,v:(cos(f)*v[0]-sin(f)*v[1],sin(f)*v[0]+cos(f)*v[1])
def rect(w): a,b=w/2,.25-w/2; return [(a,b),(-a,b),(-a,-b),(a,-b)]
bodies=[None,[(.25,0),(-.25,0)],rect(.1168),rect(.1777),rect(.25)]; D=[(r*cos(2*pi*i/96),r*sin(2*pi*i/96)) for i in range(96)]
def var(b): return (0,1,None) if b==1 else (3*b-4,3*b-3,3*b-2)
def hull(p):
    p=sorted(p)
    def h(q):
        o=[]
        for c in q:
            while len(o)>1 and X(sub(o[-1][0],o[-2][0]),sub(c[0],o[-1][0]))<=0:o.pop()
            o.append(c)
        return o[:-1]
    return h(p)+h(p[::-1])
def points(z): # (place, name)
    q=[(d,(0,i)) for i,d in enumerate(D)]
    for b in range(1,5):
        x,y,w=var(b); q+=[(add((z[x],z[y]),rot(z[w] if w is not None else 0,v)),(b,j)) for j,v in enumerate(bodies[b])]
    return q
def poly(c,h,ids):
    P=T=0; g=[0]*11; Q=[[0]*11 for _ in range(11)]; k=len(ids); cross=0
    def info(id):
        b,j=id
        if b==0: return D[j],(0,0),(0,0),0,0,(None,)*3
        x,y,w=var(b); t=(c[x],c[y]); v=rot(c[w] if w is not None else 0,bodies[b][j]); return add(t,v),t,v,hypot(h[x],h[y]),(h[w] if w is not None else 0),(x,y,w)
    def G(i,a):
        if i is not None: g[i]+=a/2
    def S(i,j,a):
        if i is not None and j is not None: Q[min(i,j)][max(i,j)]+=a/2
    for i in range(k):
        A,B=ids[i],ids[(i+1)%k]; p,ta,v,Ta,ea,(xa,ya,wa)=info(A); q,tb,s,Tb,eb,(xb,yb,wb)=info(B)
        cross+= p[1]<0<=q[1]; P+=X(p,q)/2
        if A[0]==B[0]!=0:
            u=sub(q,p); ch=N(u)*(Ta+N(ta)*ea)
            G(xa,u[1]);G(ya,-u[0]);G(wa,dot(ta,u)); S(xa,wa,u[0]);S(ya,wa,u[1]);S(wa,wa,-X(ta,u)/2); T+=N(u)*(N(ta)*ea**3/6+Ta*ea**2/2)/2
        else:
            da,db=Ta+ea*N(v),Tb+eb*N(s); ch=N(p)*db+N(q)*da+da*db
            G(xa,q[1]);G(ya,-q[0]);G(wa,-dot(q,v));G(xb,-p[1]);G(yb,p[0]);G(wb,dot(p,s))
            S(xa,yb,1);S(ya,xb,-1);S(xa,wb,s[0]);S(ya,wb,s[1]);S(wa,xb,-v[0]);S(wa,yb,-v[1]);S(wa,wb,X(v,s));S(wa,wa,-X(v,q)/2);S(wb,wb,-X(p,s)/2)
            T+=(N(p)*eb**3*N(s)/6+N(q)*ea**3*N(v)/6+da*eb**2*N(s)/2+db*ea**2*N(v)/2+ea**2*eb**2*N(v)*N(s)/4)/2
        if X(p,q)<=(0 if fault=='centre' else ch): return None
    if cross!=1: return None
    rho=T+sum(abs(Q[i][j])*h[i]*h[j] for i in range(11) for j in range(i+1,11))+sum(max(-Q[i][i],0)*h[i]**2 for i in range(11))
    if fault=='second': rho=T
    if fault=='third': rho-=T
    return P-rho,g
# sharper: the bound of one list against that list's own area P(z), and every product's sign over the box
def follow(z,ids):
    d=dict((b,a) for a,b in points(z)); q=[d[i] for i in ids]; x=[X(q[i-1],q[i]) for i in range(len(q))]; return sum(x)/2,min(x)
used=over=neg=n=0; worst=-9
while used<1500:
    n+=1; f=10**uniform(-2,-.2); c=[uniform(-.12,.12) if i in(0,1) or i%3 in(2,0) else uniform(-1.6,1.6) for i in range(11)]
    m=choice('tab'); h=[f*(1 if m!='t' else .01) if i>3 and i%3==1 else f*.3*(1 if m!='a' else .01) for i in range(11)]
    ids=[x[1] for x in hull(points(c))]; ids=[x for x in ids if random()>.3]
    if len(ids)<3: continue
    q=poly(c,h,ids)
    if not q: continue
    used+=1
    for t in range(40):
        z=[c[i]+h[i]*choice((-1,1)) for i in range(11)]; a,x=follow(z,ids); lin=q[0]+sum(q[1][i]*(z[i]-c[i]) for i in range(11)); worst=max(worst,lin-a); over+=lin-a>1e-12; neg+=x<=0
assert used==1500
print(f"{fault or 'as written':11} lists {used} of {n}: lower bound above P(z) {over} times of {40*used} (worst {worst:.1e}); a product not positive {neg} times")
sys.exit(1 if over or neg else 0)

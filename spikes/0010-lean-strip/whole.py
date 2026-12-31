#!/usr/bin/env python3
"""whole.py HEAD TREE: turns the leaves of a tree of trees.py (MODE=1) into the whole numbers that lean/Leaf.lean checks, and checks each one in the same way. The weights are only a proposal.
A sine is over 2^48, known to within 1. A length is over 2^40. A place's coefficient may be at most P. Angles are in steps of 180/1152 degrees, mod 2304.
Used of h: 0 <= h <= 1/2, the sum over the 144 places is at most M/2^40, the width at place 0 is the least of the 72, convexity, and the rows. Each row gives up 3 (in 1/2^48) for its errors, each convexity 2.
A step is (x, neg, half, k): k = 0..4: the circuit k is broken there, and the width and the circuits before k are not. k = 5: the width is over A.
A row is (step, 0): what is broken, or (step, 1 + i): the relation i is not. For step = 31: 4i + end: the circuit i, under the kind of the first step, is not broken at that one of the four ends."""
import sys,math
from decimal import Decimal as D, getcontext
getcontext().prec=60; F,H,G=16,1152,2304; PI=D('3.14159265358979323846264338327950288419716939937510582'); SC,LC=2**48,2**40; M=25198950344049; P=2**18*SC; BITS=44; NC=5
def sine(x):
    s=u=x; k=1
    while abs(u)>D(10)**-50: u=-u*x*x/((k+1)*(k+2)); k+=2; s+=u
    return s
S0=[int((sine(PI*min(k,H-k)/H)*SC+D('0.5'))//1) for k in range(H+1)]; S=lambda k:S0[k%G] if k%G<=H else -S0[k%G-H]
class Shape:
    def __init__(o,name):
        d={l.split()[0]:l.split()[1:] for l in open(name) if l.strip()}; k=[int(x.split(':')[0])*F for x in d['S']]; b=[int((D(x.split(':')[1])*LC).to_integral_value()) for x in d['S']]; assert k[:2]==[0,H] and b[1]==0 and 72*b[0]>=M; o.k,o.b=k,b; n=len(k); R=[]
        for i in range(n):
            for j in range(i+1,n):
                if (k[j]-k[i])%G==H:
                    if (i,j)!=(0,1): R.append(([(k[i],SC),(k[j],SC)],(b[i]+b[j])*SC,1.))
                    continue
                for m in range(j+1,n):
                    v=[S(k[m]-k[j]),S(k[i]-k[m]),S(k[j]-k[i])]
                    if all(x>9 for x in v) or all(x<-9 for x in v): v=[abs(x) for x in v]; R.append((list(zip((k[i],k[j],k[m]),v)),v[0]*b[i]+v[1]*b[j]+v[2]*b[m],max(v)/SC))
        o.R=[R[int(i)] for i in d['O']]; assert len(R)==NC; o.W=([(0,SC),(H,SC)],b[0]*SC,1.)
        assert sum(abs(x) for x in b)<1.4*LC                     # so a right side with three wrong sines is wrong by under 3/2 and a row by under 3
ENDS=((0,0,0),(0,0,1),(0,1,0),(0,1,1))
def terms(o,i,x,neg,half): t=(o.W if i==5 else o.R[i]); return [((x+half*H+(-a if neg else a))%G,q) for a,q in t[0]],t[1]
def row(o,p,s,j):
    if s==31: i,e=divmod(j,4); assert p[0][:3]==(0,0,0) and i<p[0][3]<5; return (*terms(o,i,*ENDS[e]),-1)
    x,neg,half,k=p[s]
    if j==0: return (*terms(o,k,x,neg,half),1)
    i=j-1; assert k<5 and (i<k or i==5); return (*terms(o,i,x,neg,half),-1)
def check(o,p,leaf,full=False):
    rw,sp,wd,reg=leaf; c={}; r=0; tot=0
    def add(y,z): c[y%G]=c.get(y%G,0)+z
    for s,j,w in rw:
        assert 0<=w<2**BITS; t,z,sg=row(o,p,s,j); r+=w*(sg*z-3*LC); tot+=w
        for y,q in t: add(y,sg*w*q)
    for y,a,b,w in sp: assert 0<=w<2**BITS and 0<a and 0<b and a+b<=32; r-=2*w*LC; add(y-a,w*S(b)); add(y+b,w*S(a)); add(y,-w*S(a+b)); tot+=w
    for j,w in wd: assert 0<=w<2**BITS and 0<j<72; add(j*F,w*SC); add(j*F+H,w*SC); add(0,-w*SC); add(H,-w*SC); tot+=w
    assert len(reg)==144
    for j,w in enumerate(reg): assert 0<=w<2**BITS; r-=2*w*LC; add(j*F-F,w*S(F)); add(j*F+F,w*S(F)); add(j*F,-w*S(2*F)); tot+=w
    if full: return c
    if tot>=2**45 or any(z>(0 if y%F else P) for y,z in c.items()): return -1
    return r-P*M
def convert(o,p,items,scale=1-4e-6):
    f=2**18*M/LC*1e-9*scale; rw={}; sp={}; wd=[]; reg=[0]*144; used=set(range(0,G,F))
    def put(s,j,w,t): rw[s,j]=rw.get((s,j),0)+round(w/t)
    for t in items:
        z=t.split(','); a=list(map(int,z[1:-1])); w=int(z[-1])*f
        if z[0]=='c':
            y,l,r=a; used.add(y)
            if l==r==F and y%F==0: reg[y//F]=round(w)
            else: sp[y]=[l,r,round(w)]
        elif z[0]=='w': assert a[0]%F==0; wd.append((a[0]//F,round(w)))
        elif z[0]=='d': put(0,6,w,1.)
        else:
            s,j=a
            if s==-1: put(31,j,w,o.R[j//4][2])
            else:
                x,neg,half,k=p[s]
                if j==0: put(s,0,w,1. if k==5 else o.R[k][2])
                else:
                    lo=p[0][3] if s and (x,neg,half) in ENDS else 0; known=x%H==0 or any(q[0]%H==x%H and q[3]<5 for q in p[:s]); i=([] if known else [5])+list(range(lo,NC)); i=i[j-1]; put(s,i+1,w,1. if i==5 else o.R[i][2])
    rw=[(s,j,w) for (s,j),w in rw.items() if w]; wd=[x for x in wd if x[1]]
    for s,j,_ in rw: used|={y for y,_ in row(o,p,s,j)[0]}
    # the angles in use: a neighbour of each of them
    Y=sorted(used|{y%G for x,_,_,_ in [] for y in ()}); m=len(Y); at={y:i for i,y in enumerate(Y)}
    nb=lambda i:(Y[i]-Y[i-1] if i else G-Y[-1],Y[i+1]-Y[i] if i<m-1 else G-Y[i]); c={}
    def conv(y,q):
        a,b,_=sp.setdefault(y,[*nb(at[y]),0])
        for z,k in((y-a,S(b)),(y+b,S(a)),(y,-S(a+b))): c[z%G]=c.get(z%G,0)+q*k
    for s,j,w in rw:
        t,_,sg=row(o,p,s,j)
        for y,q in t: c[y]=c.get(y,0)+sg*w*q
    for y,(a,b,w) in list(sp.items()): conv(y,w)
    for _ in range(100000):
        bad=[y for y,z in c.items() if y%F and z>0]
        if not bad: break
        for y in bad:
            if c[y]>0:
                if y not in at: Y.append(y); Y.sort(); m=len(Y); at.clear(); at.update((v,i) for i,v in enumerate(Y))
                a,b=sp[y][:2] if y in sp else nb(at[y]); q=-(-c[y]//S(a+b)); conv(y,q); sp[y][2]+=q
    l=rw,[(y,*q) for y,q in sorted(sp.items()) if q[2]],wd,reg; q=max(z for y,z in check(o,p,l,True).items() if y%F==0)
    return l if q<=P or scale<.99 else convert(o,p,items,scale*P/q*(1-1e-7))
def walk(o,name):
    """each leaf with its path"""
    I=iter(l.split() for l in open(name)); st=[()]
    while st:
        p=st.pop(); l=next(I)
        if l[0]=='B':
            x,g,e=map(int,l[1:]); a=(x,int(g<0),e); assert 0<=x<H and (p or a==(0,0,0)); lo=p[0][3] if p and a in ENDS else 0; known=x==0 or any(q[0]==x and q[3]<5 for q in p)
            st+=[p+((*a,k),) for k in ([] if known else [5])+list(range(lo,NC))][::-1]
        else: yield p,l[1:]
    assert next(I,None) is None
if __name__=='__main__':
    o=Shape(sys.argv[1]); part,of=map(int,sys.argv[3].split('/')) if len(sys.argv)>3 else (0,1); n=bad=0; low=9; top=0; deep=0
    for i,(p,it) in enumerate(walk(o,sys.argv[2])):
        if i%of!=part: continue
        l=convert(o,p,it); z=check(o,p,l); n+=1; bad+=z<=0; low=min(low,z/(P*M)); top=max(top,*(q[-1] for x in l[:3] for q in x),*l[3]); deep=max(deep,len(p))
    print('%s: %d leaves, %d refused, least room %.2e, greatest weight 2^%.1f, at most %d deep'%('REFUSED' if bad else 'ACCEPTED',n,bad,low,math.log2(top),deep)); sys.exit(bad>0)

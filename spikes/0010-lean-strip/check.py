"""check.py START HEAD TREE [fault ..]: checks in whole numbers that the polygon of HEAD holds a congruent copy of every closed curve of length 1. Shares no code with trees.py. See README.md for the argument.
Angles are in steps of 180/1152 degrees. START says where the angles are counted from, and what is then known:
  places  the turn of F3 in docs/0010, and there the place with the least width: w(y) >= w(0) for the places y (multiples of 16), and h over the 144 places adds to at most 25198950344049/2^40
  angles  the angle with the least width: w(y) >= w(0) for all y, and h over the 144 places adds to at most M = 1/(2 sin(180/144 deg))
In both w(0) <= A.
Sines and factors are whole numbers over 2^60, each wrong by at most 2; lengths in HEAD are taken as they are written. The curve passes through 0, so 0 <= h <= 1/2, and an error d in a factor costs at most d/2.
With a fault the tree is changed first, and has to be refused: drop, less, more, shift, kind, branch, child."""
import sys
from fractions import Fraction as Q
from itertools import combinations
B=60; ONE=1<<B; G=2304; H=1152
def pi_int(b):
    """pi over 2^b, from Machin's formula"""
    def at(k):
        x=(1<<b+20)//k; s=x; n=3; sg=-1
        while x: x//=k*k; s+=sg*(x//n); n+=2; sg=-sg
        return s
    return (4*(4*at(5)-at(239)))>>20
PI=pi_int(100)
def sin_int(k):
    """sin(k 180/1152 deg) over 2^60"""
    k%=G
    if k>=H: return -sin_int(k-H)
    if k>H//2: k=H-k
    x=PI*k//H; t=x; s=x; n=1
    while t: t=-(t*x>>100)*x>>100; t//=(n+1)*(n+2); s+=t; n+=2; t=0 if abs(t)<4 else t
    return (s+(1<<39))>>40
SIN=[sin_int(k) for k in range(G)]; assert SIN[0]==0 and SIN[576]==ONE and abs(SIN[192]-ONE//2)<=1 and all(abs(SIN[k]**2+SIN[(k+576)%G]**2-ONE**2)<4*ONE for k in range(G))
class Poly:
    def __init__(o,name,start):
        assert start in('places','angles'); o.places=start=='places'; d={}
        for l in open(name):
            z=l.split()
            if z: d[z[0]]=z[1:]
        side=[x.split(':') for x in d['S']]; k=[int(x)*16 for x,_ in side]; b=[Q(y) for _,y in side]; assert k[0]==0 and k[1]==H and b[1]==0 and len(set(k))==len(k); o.A=b[0]; o.k,o.b=k,b
        rel=[]
        for z in [*combinations(range(len(k)),2),*combinations(range(len(k)),3)]:
            if len(z)==2:
                if (k[z[1]]-k[z[0]])%G==H and z!=(0,1): rel.append((z,(ONE,ONE)))
            else:
                p,q,r=z; v=[SIN[(k[r]-k[q])%G],SIN[(k[p]-k[r])%G],SIN[(k[q]-k[p])%G]]
                if all(x>9 for x in v) or all(x<-9 for x in v): v=[abs(x) for x in v]; m=max(v); rel.append((z,tuple(x*ONE//m for x in v)))
        rel.sort(); assert sorted(map(int,d['O']))==list(range(len(rel))); o.rel=[rel[int(i)] for i in d['O']]
        o.c=[([(k[i],f) for i,f in zip(z,v)],sum(f*b[i] for i,f in zip(z,v))/ONE) for z,v in o.rel]            # sum f h(k) > right side: the circuit is broken
        o.M=Q(25198950344049,2**40) if o.places else Q(ONE,2*(SIN[8]-1)); assert 72*o.A>=o.M,'the strip is too narrow for this start'
        # the corners, in floating point: only to name the area
        import math
        t=sorted(range(len(k)),key=lambda i:k[i]); V=[]
        for i,j in zip(t,t[1:]+t[:1]):
            p,q=math.pi*k[i]/H,math.pi*k[j]/H; D=math.sin(q-p); assert D>0; V.append(((float(b[i])*math.sin(q)-float(b[j])*math.sin(p))/D,(float(b[j])*math.cos(p)-float(b[i])*math.cos(q))/D))
        o.area=sum(V[i-1][0]*V[i][1]-V[i][0]*V[i-1][1] for i in range(len(V)))/2
        assert all(x*math.cos(math.pi*a/H)+y*math.sin(math.pi*a/H)<=float(c)+1e-12 for x,y in V for a,c in zip(k,b)),'a side does not touch the polygon'
FIRST=((0,1,0),(0,1,1),(0,-1,0),(0,-1,1))
def relation(P,k,x,g,e):
    """(terms, right side, error): kind -1 is w(x) >= A"""
    if k==-1: return [(x,ONE),(x+H,ONE)],P.A
    c,r=P.c[k]; return [(x+H*e+g*u,f) for u,f in c],r
def children(P,path,x,g,e):
    low=path[0][3] if path and (x,g,e) in FIRST else 0
    known=x%H==0 or any(s[0]%H==x%H and s[3]>=0 for s in path)
    return ([] if known else [-1])+list(range(low,len(P.c)))
def leaf(P,path,items):
    """the room that is left, over 0 if the case is impossible"""
    c={}; rhs=Q(0); err=0
    def add(terms,r,w,sg):
        nonlocal rhs,err
        for y,f in terms: c[y%G]=c.get(y%G,0)+sg*w*f
        rhs+=sg*w*r; err+=3*w*(len(terms)+1)                         # every factor and the right side: under 3 units of 2^-60 (lengths are under 1)
    for t in items:
        z=t.split(','); w=int(z[-1]); a=[int(x) for x in z[1:-1]]; assert w>=0
        if z[0]=='c':
            y,l,r=a; assert l>0 and r>0 and l+r<H; add([(y-l,SIN[r]),(y+r,SIN[l]),(y,-SIN[l+r])],Q(0),w,1)
        elif z[0]=='w': y,=a; assert 0<=y<H and (y%16==0 or not P.places); add([(y,ONE),(y+H,ONE),(0,-ONE),(H,-ONE)],Q(0),w,1)
        elif z[0]=='d': assert a==[0]; add([(0,ONE),(H,ONE)],P.A,w,-1)
        elif z[0]=='r':
            s,j=a
            if s==-1: k,i=divmod(j,4); assert path and 0<=k<path[0][3]; add(*relation(P,k,*FIRST[i]),w,-1)
            else:
                assert 0<=s<len(path) and j>=0; x,g,e,k=path[s]
                if j==0: add(*relation(P,k,x,g,e),w,1)
                else: before=[q for q in children(P,path[:s],x,g,e) if q<k]; add(*relation(P,before[j-1],x,g,e),w,-1)
        else: raise AssertionError('no such item')
    top=max([v for y,v in c.items() if y%16==0]+[0]); rest=sum(v for y,v in c.items() if y%16 and v>0)
    return (rhs*ONE-Q(err)-Q(rest,2)-top*P.M)/ONE/10**9
def check(P,lines):
    it=iter(lines); st=[()]; n=0; low=None; deep=0; br=0
    while st:
        path=st.pop(); l=next(it,None); assert l,'the file ends inside the tree'; z=l.split()
        if z[0]=='B':
            x,g,e=map(int,z[1:]); assert 0<=x<H and g in(1,-1) and e in(0,1); assert path or (x,g,e)==FIRST[0]; st+=[path+((x,g,e,k),) for k in children(P,path,x,g,e)][::-1]; br+=1
        else:
            assert z[0]=='L'; r=leaf(P,path,z[1:]); assert r>0,'leaf %d has no room: %.3e'%(n,float(r)); low=r if low is None else min(low,r); n+=1; deep=max(deep,len(path))
    assert next(it,None) is None,'lines are left over'; return n,br,deep,float(low)
def spoil(L,how):
    """one planted fault, in a leaf in the middle of the file"""
    L=list(L); i=[j for j,l in enumerate(L) if l[0]=='L' and ' r,' in l]; i=i[len(i)//2]; z=L[i].split(); r=[j for j,t in enumerate(z) if t[0]=='r']; j=max(r,key=lambda j:int(z[j].split(',')[-1])); t=z[j].split(',')
    if how=='drop': del z[j]
    elif how=='less': t[-1]=str(int(t[-1])*3//4); z[j]=','.join(t)
    elif how=='more': t[-1]=str(int(t[-1])*4//3); z[j]=','.join(t)
    elif how=='shift': k=max((k for k,q in enumerate(z) if q[0]=='c'),key=lambda k:int(z[k].split(',')[-1])); q=z[k].split(','); q[1]=str((int(q[1])+16)%G); z[k]=','.join(q)
    elif how=='kind': t[1]=str(int(t[1])+40); z[j]=','.join(t)
    elif how=='branch': b=[k for k,l in enumerate(L) if l[0]=='B']; k=b[len(b)//2]; q=L[k].split(); q[2]=str(-int(q[2])); L[k]=' '.join(q)
    elif how=='child': del L[i]
    else: raise SystemExit('no such fault')
    if how not in('branch','child'): L[i]=' '.join(z)
    return L
if __name__=="__main__":
    P=Poly(sys.argv[2],sys.argv[1]); L=[l.strip() for l in open(sys.argv[3]) if l.strip()]
    if len(sys.argv)>4:
        for how in sys.argv[4:]:
            try: check(P,spoil(L,how))
            except (AssertionError,IndexError) as x: print('%s: refused, %s %s'%(how,type(x).__name__,x))
            else: raise SystemExit('%s: ACCEPTED. The checker is wrong'%how)
    else: n,b,d,low=check(P,L); print('ACCEPTED: area %.7f, %d circuits, %d leaves, %d branches, at most %d deep, least room %.2e'%(P.area,len(P.c),n,b,d,low))

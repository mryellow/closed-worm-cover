"""trees.py HEAD n[,n..] SECONDS PROCESSES OUT [CAND 3]: makes the trees for runs of n places (1..71; 72 is "no run"), for the hexagon of the file HEAD. Needs numpy and scipy. Not trusted: check.py decides.
MODE (environment) says where the angles are counted from. 1, the one that is used, with n = 1: the least width of the 72 places, as in docs/0010. 0: a run of n places with the fact M. 2: the fact M at one place. 3: the least of GAM f_0 + sum c (f_t + f_-t).
4: the least width of all 1152 angles. For 0 also F: steps between places, and BIS=1: branches w >= A or w <= A at the ends of the run. EST=999: only an estimate from random ways down.
HEAD: 'S k:b ..' the sides n(u).p <= b with u = k places of 2.5 deg, the first two 0:A and 72:0.   'O i ..' the order of the circuits.   'M t:c ..' the shifts in places, with weights.
Angles are in steps of 2.5/16 deg, 2304 in all. A file OUT.n has the lines, from the top down:  B x g e  a branch at the angle x, the sign g, the half turn e.  L item ..  a leaf: whole weights in 1e-9:
  c,y,a,b,w  convexity at y with neighbours a and b steps away    d,k,w  f <= 0 at the place k of the run    l,w and u,w  f >= 0 just before and just after it    w,y,w  w(y) >= w(0)
  m,w  the fact M    t,i,w  f+ >= f at the place i, at most as heavy as M    r,s,j,w  the row j of the step s of the path (s = -1: the ends)"""
import sys,math,time,numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
from multiprocessing import Pool
import os
F=int(os.environ.get('F','16')); MODE=int(os.environ.get('MODE','0')); GAM=float(os.environ.get('GAM','1')); DEEP=int(os.environ.get('DEEP','4')); BIS=int(os.environ.get('BIS','0')); Q=16//F; NP=72*Q; HF=1152; G=2304; g0=math.pi/HF; PL=np.arange(0,G,F); fine=np.arange(G); TOL=1e-5; SM=math.sin(F*g0); BIGM=25198950344049/2**40*Q if os.environ.get('MODE')!='4' else 1/(2*math.sin(math.pi/144/Q))*(1+1e-12)
def circuits(k,b):
    n=len(k); u=[math.pi*x/72 for x in k]; C=[]
    for i in range(n):
        for j in range(i+1,n):
            if (k[j]-k[i])%72==0:
                if (k[j]-k[i])%144==72 and (i,j)!=(0,1): C.append(((i,1.),(j,1.)))
                continue
            for m in range(j+1,n):
                p,q,x=math.sin(u[m]-u[j]),math.sin(u[i]-u[m]),math.sin(u[j]-u[i])
                if min(abs(p),abs(q))<1e-12: continue
                if (p>0)==(q>0)==(x>0): t=max(abs(p),abs(q),abs(x)); C.append(((i,abs(p)/t),(j,abs(q)/t),(m,abs(x)/t)))
    return [([(k[a]*16,l) for a,l in c],sum(l*b[a] for a,l in c)) for c in C]
class Shape:
    def __init__(o,name):
        H={l[0]:l.split()[1:] for l in open(name) if l.strip()}; P=[x.split(':') for x in H['S']]; o.k=[int(a) for a,_ in P]; o.b=[float(b) for _,b in P]; o.A=o.b[0]; C=circuits(o.k,o.b); o.C=[C[int(i)] for i in H['O']]; o.nc=len(C); assert sorted(map(int,H['O']))==list(range(o.nc))
        o.M=[(int(a)*Q,float(b)) for a,b in (x.split(':') for x in H['M'])]; o.c2=2*sum(c for _,c in o.M)
        t=sorted(range(len(o.k)),key=lambda i:o.k[i]%144); V=[]
        for i,j in zip(t,t[1:]+t[:1]):
            U=np.array([[math.cos(math.pi*o.k[x]/72),math.sin(math.pi*o.k[x]/72)] for x in(i,j)]); V.append(np.linalg.solve(U,[o.b[i],o.b[j]]))
        x,y=np.array(V).T; o.area=float(np.dot(x,np.roll(y,-1))-np.dot(y,np.roll(x,-1)))/2; o.V=V
        assert all(sum(p*q for p,q in zip(v,(math.cos(math.pi*k/72),math.sin(math.pi*k/72))))<=b+1e-9 for v in V for k,b in zip(o.k,o.b)),'a side does not touch'
def neg(r): return ([(a,-q) for a,q in r[0]],-r[1])
class Run:
    """the trees for one n"""
    def __init__(o,S,n):
        o.S,o.n=S,n; A=S.A; o.fix=[(('d',k),[(k*F,-1.),(k*F+HF,-1.)],-A) for k in range(n)]
        if n<NP: o.fix+=[(('l',),[(-F,1.),(-F+HF,1.)],A),(('u',),[(n*F,1.),(n*F+HF,1.)],A)]
        m={}
        for k in range(n):
            for t,c in S.M:
                for i in((k+t)%NP,(k-t)%NP):
                    if i>=n: m[i]=m.get(i,0)+c
        o.m=m if n<NP else {}; o.ends=[(0,1,0),(0,1,1),((n-1)*F,-1,0),((n-1)*F,-1,1)] if n<NP else []
        # one place in place of a run: MODE 1 the least width, 2 the fact M at one place, 3 the least of GAM f_0 + sum c (f_t + f_-t)
        if MODE:
            f=lambda j,z:[(j*F,z),(j*F+HF,z)]; o.ends=[(0,1,0),(0,1,1),(0,-1,0),(0,-1,1)]; o.fix=[(('d',0),f(0,-1.),-A)]
            if MODE==1: o.fix+=[(('w',j*F),f(j,1.)+f(0,-1.),0.) for j in range(1,NP)]
            if MODE==4:                                                 # the least width over all 1152 angles; the sum over the places from there is at most 1/(2 sin(180/144 deg))
                o.fix+=[(('w',y),[(y,1.),(y+HF,1.),(0,-1.),(HF,-1.)],0.) for y in sorted({j*F for j in range(1,NP)}|{z%HF for x in(1,2,4,8) for z in(x,-x)})]
            if MODE==3:
                L=lambda j,z:f(j,z*GAM)+[y for t,c in S.M for i in(j+t,j-t) for y in f(i,z*c)]; o.fix=[(('g',),L(0,-1.),-A*(GAM+S.c2))]+[(('w',j),L(j,1.)+L(0,-1.),0.) for j in range(1,NP)]
            if MODE!=2: o.m={}
    def cond(o,k,x,g,e):
        if k<0: return [(x,1.),(x+HF,1.)],o.S.A
        if g==0: return [(x,-1.),(x+HF,-1.)],-o.S.A
        C,R=o.S.C[k]; return [(x+HF*e+g*u,l) for u,l in C],R
    def noW(o,q,x): return (x%F==0 and (x//F)%NP<o.n and MODE!=3) or any(s[0]%HF==x%HF and s[3]>=0 for s in q)
    def kinds(o,q,x,g,e):
        if g==0: return [-1,0]
        lo=q[0][3] if q and (x,g,e) in o.ends else 0
        return ([] if o.noW(q,x) else [-1])+list(range(lo,o.S.nc))
    def rows(o,q):
        """[(label, terms, right side)] of the case"""
        R=[]
        if q and o.ends: R+=[(('r',-1,4*k+i),)+neg(o.cond(k,*p)) for k in range(q[0][3]) for i,p in enumerate(o.ends)]
        for s,(x,g,e,k) in enumerate(q):
            K=[] if g==0 else o.kinds(q[:s],x,g,e); K=K[:K.index(k)] if K else K; R+=[(('r',s,0),)+o.cond(k,x,g,e)]+[(('r',s,j+1),)+neg(o.cond(kk,x,g,e)) for j,kk in enumerate(K)]
        return R
    def lp(o,q):
        """(value, h, Y) or (value, leaf, Y)"""
        L=o.fix+o.rows(q); Y=np.unique(np.r_[PL,[a%G for _,r,_ in L for a,_ in r]]).astype(int); m=len(Y); at=np.zeros(G,int); at[Y]=np.arange(m); u=np.roll(Y,1).astype(float); v=np.roll(Y,-1).astype(float); u[0]-=G; v[-1]+=G; i=np.arange(m)
        I=[i,i,i]; J=[(i-1)%m,(i+1)%m,i]; D=[np.sin((v-Y)*g0)/SM,np.sin((Y-u)*g0)/SM,-np.sin((v-u)*g0)/SM]; I2,J2,D2,rh=[],[],[],[0.]*m
        for z,(_,r,R) in enumerate(L):
            for a,c in r: I2.append(m+z); J2.append(at[a%G]); D2.append(c)
            rh.append(R)
        nr=m+len(L); M=sorted(o.m); np_=len(M)
        if M:
            for k in range(o.n): I2+=[nr,nr]; J2+=[at[k*F],at[k*F+HF]]; D2+=[-o.S.c2]*2
            rh.append(-o.S.c2*o.n*o.S.A)
            for z,p in enumerate(M): I2+=[nr,nr+1+z,nr+1+z,nr+1+z]; J2+=[m+z,m+z,at[p*F],at[p*F+HF]]; D2+=[-1.,1.,-o.m[p],-o.m[p]]; rh.append(-o.m[p]*o.S.A)
        N=len(rh); A=sp.csr_matrix((np.r_[tuple(D)+(D2,)],(np.r_[tuple(I)+(I2,)],np.r_[tuple(J)+(J2,)])),shape=(N,m+np_)); c=np.zeros(m+np_); c[at[PL]]=1/BIGM; r=np.array(rh)
        z=linprog(c,A_ub=-A,b_ub=-r,method='highs')
        if z.status!=0:
            e=np.zeros(N); e[m:]=1; e[nr+1:]=0; B=sp.hstack([A,sp.csr_matrix(e[:,None])]).tocsr()
            for big in(30.,300.,3000.):
                z=linprog(np.r_[c,big],A_ub=-B,b_ub=-r,method='highs')
                if z.status==0 and (z.fun>1+TOL or z.x[-1]<1e-9): break
            else: raise ValueError('no weights')
        if z.fun<=1+TOL: return z.fun,z.x[:m],Y
        w=-z.ineqlin.marginals; T=[]; W=lambda x:round(x*1e9)
        for j in np.where(w[:m]>1e-9)[0]: T.append("c,%d,%d,%d,%d"%(Y[j],Y[j]-u[j],v[j]-Y[j],W(w[j]/SM)))
        for j,(l,_,_) in enumerate(L):
            if W(w[m+j])>0: T.append(','.join(map(str,l))+",%d"%W(w[m+j]))
        if M and W(w[nr])>0:
            T.append("m,%d"%W(w[nr])); T+=["t,%d,%d"%(p,min(W(w[nr]),W(w[nr+1+z]))) for z,p in enumerate(M) if W(w[nr+1+z])>0]
        return z.fun,"L "+' '.join(T),Y
    def pick(o,q,h,Y,cand):
        j=np.searchsorted(Y,fine,side='right')-1; a=Y[j]; k=(j+1)%len(Y); b=np.where(k==0,Y[0]+G,Y[k]); H=(h[j]*np.sin((b-fine)*g0)+h[k]*np.sin((fine-a)*g0))/np.sin((b-a)*g0); Wd=H+np.roll(H,-HF)-o.S.A; g=[]
        for s in(1,-1):
            T=np.max([sum(l*np.roll(H,-s*u) for u,l in C)-R for C,R in o.S.C],0); v=np.maximum(T,Wd); g+=[v[:HF],np.r_[v[HF:]]]
        g=np.array(g)
        for x,s,e,_ in [z for z in q if z[1]]: g[(0 if s>0 else 2)+e,x]=9
        P=g[:,::F].copy(); C=[]; low=min(P.min(),0)
        while len(C)<cand:
            f,x=np.unravel_index(np.argmin(P),P.shape); v=P[f,x]
            if v>-3e-5 or v>.25*low: break
            C.append((int(x)*F,1 if f<2 else -1,int(f%2))); P[f,max(0,x-2):x+3]=9
        if not C:
            f,x=np.unravel_index(np.argmin(g),g.shape)
            if g[f,x]>-1e-7: raise ValueError('a curve is left, %.6f, n = %d, %s'%(float(np.dot(h[np.isin(Y,PL)],np.ones(2*NP)))/BIGM,o.n,q))
            C=[(int(x),1 if f<2 else -1,int(f%2))]
        return C
    def bis(o,q):
        """the middles of the two stretches in which the ends of the dip lie"""
        if not BIS or o.n==NP: return []
        a,b=-F,0; c,d=(o.n-1)*F,o.n*F
        for x,g,_,k in q:
            if g==0:
                if x<=0: a,b=(x,b) if k<0 else (a,x)
                else: c,d=(c,x) if k<0 else (x,d)
        return [((l+h)//2,0,0) for l,h in((a,b),(c,d)) if h-l>1]
    def tree(o,end,cand,q0=(),cap=10**9):
        st=[(q0,)+o.lp(q0)]; out=[]; nl=0
        while st:
            if time.time()>end or nl>cap: return None,nl,len(st)
            q,v,h,Y=st.pop()
            if v>1+TOL: out.append(h); nl+=1; continue
            best=None
            for p in ([o.ends[0]] if not q and o.ends else o.pick(q,h,Y,cand)+o.bis(q)):
                K=[(q+(p+(k,),),)+o.lp(q+(p+(k,),)) for k in o.kinds(q,*p)]; sc=sum(math.exp(-60*(z[1]-.9)) for z in K if z[1]<=1+TOL)
                if best is None or sc<best[0]: best=(sc,p,K)
                if sc==0: break
            out.append("B %d %d %d"%best[1]); st+=best[2][::-1]
        return out,nl,0
def job(a):
    name,n,end,cand,q=a
    try: return Run(Shape(name),n).tree(end,cand,q)
    except ValueError as x: return str(x),0,0
def probe(a):
    """one random way down: the product of the numbers of open children on it times the leaves met is a fair estimate of the number of leaves"""
    name,n,cand,seed=a; R=Run(Shape(name),n); rnd=np.random.default_rng(seed); q=(); m=1.; tot=0.; d=0; v,h,Y=R.lp(q)
    while True:
        best=None
        for p in ([R.ends[0]] if not q and R.ends else R.pick(q,h,Y,cand)):
            K=[(q+(p+(k,),),)+R.lp(q+(p+(k,),)) for k in R.kinds(q,*p)]; w=[math.exp(-60*(z[1]-.9)) for z in K if z[1]<=1+TOL]; sc=sum(w)
            if best is None or sc<best[0]: best=(sc,p,K,w)
            if sc==0: break
        O=[z for z in best[2] if z[1]<=1+TOL]; tot+=m*(len(best[2])-len(O))
        if not O: return tot,d
        pr=np.array(best[3])**.5; pr/=pr.sum(); i=rnd.choice(len(O),p=pr); m/=pr[i]; q,v,h,Y=O[i]; d+=1         # the heavier child is taken more often
def split(a):
    """one branch: the line and the cases below it, or the leaf"""
    name,n,cand,q=a; R=Run(Shape(name),n); v,h,Y=R.lp(q)
    if v>1+TOL: return [h]
    best=None
    for p in ([R.ends[0]] if not q and R.ends else R.pick(q,h,Y,cand)):
        K=[(q+(p+(k,),),R.lp(q+(p+(k,),))[0]) for k in R.kinds(q,*p)]; sc=sum(math.exp(-60*(v-.9)) for _,v in K if v<=1+TOL)
        if best is None or sc<best[0]: best=(sc,p,K)
    return ["B %d %d %d"%best[1]]+[q for q,_ in best[2]]
if __name__=="__main__":
    A=sys.argv; S=Shape(A[1]); N=[x for y in A[2].split(',') for x in (range(int(y.split('-')[0]),int(y.split('-')[1])+1) if '-' in y else [int(y)])]; cand=int(A[6]) if len(A)>6 else 3; t0=time.time(); end=t0+float(A[3])
    print("area %.7f, A %.7f, %d circuits, mode %d"%(S.area,S.A,S.nc,MODE),flush=True)
    if os.environ.get('EST'):
        with Pool(int(A[4])) as p:
            for n in N:
                R=[]; it=p.imap_unordered(probe,[(A[1],n,cand,i) for i in range(int(os.environ['EST']))])
                try:
                    for z in it:
                        R.append(z)
                        if time.time()>end: break
                except ValueError as x: print('n %d: STOPPED %s'%(n,x)); p.terminate(); sys.exit(1)
                v=np.array([z[0] for z in R]); print("n %d: about %.0f leaves, +- %.0f, from %d ways down, %.0f deep"%(n,v.mean(),v.std()/len(v)**.5,len(v),np.mean([z[1] for z in R])),flush=True)
            p.terminate(); sys.exit()
    with Pool(int(A[4])) as p:
        T=[]; P=[[()] for _ in N]
        for _ in range(DEEP):
            J=[(i,z) for i,q in enumerate(P) for z in range(len(q)) if not isinstance(q[z],str)]; R=dict(zip(J,p.map(split,[(A[1],N[i],cand,P[i][z]) for i,z in J],chunksize=1))); P=[[y for z,x in enumerate(q) for y in (R[i,z] if (i,z) in R else [x])] for i,q in enumerate(P)]
        J=[(i,z) for i,q in enumerate(P) for z in range(len(q)) if not isinstance(q[z],str)]; R=dict(zip(J,p.map(job,[(A[1],N[i],end,cand,P[i][z]) for i,z in J],chunksize=1)))
    tot=0; bad=0
    for i,q in enumerate(P):
        r=[R[i,z] for z in range(len(q)) if (i,z) in R]; no=[x for x in r if x[0] is None]; left=[x[0] for x in r if isinstance(x[0],str)]; nl=sum(x[1] for x in r)+sum(isinstance(x,str) and x[0]=='L' for x in q)
        tot+=nl; bad+=bool(no or left); print("n %d: %s, %d leaves, %d of %d parts not done%s"%(N[i],'NOT DONE' if no or left else 'done',nl,len(no),len(r),'. STOPPED: '+left[0] if left else ''),flush=True)
        if not no and not left: open("%s.%d"%(A[5],N[i]),'w').write('\n'.join(y for z,x in enumerate(q) for y in (R[i,z][0] if (i,z) in R else [x]))+'\n')
    print("%d of %d trees done, %d leaves, %.0f s"%(len(N)-bad,len(N),tot,time.time()-t0))

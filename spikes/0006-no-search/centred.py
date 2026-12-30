"""The two values for covers with a centre. centred.py N M ROUNDS SECONDS STARTS THREADS SEED
S has N directions in a half turn. Places are looked for by turns of 1/M of that step, then improved by 1/32. Escapes are tested at turns of 1/32.
From below: the least hull of a pool of curves. From above: hull/scale^2, the scale being the least length of a curve that escapes it.
A curve is sum a_k [-e_k,e_k], length 4 sum a, h(v)=sum a_k |cos|. It escapes S if at each turn and flip some h_K(j-t) >= h_S(j); for a fixed choice of j that is a linear program.
IN=file goes on from such a file. CHECK=w,b tests a rectangle in place of all this. OUT=file keeps the curves."""
import sys,ctypes,os,time,numpy as np
N,M,R,SEC,ST,TH,SEED=[(float if i==3 else int)(x) for i,x in enumerate(sys.argv[1:8])]; X=32; F=N*X; Q=2*N
L=ctypes.CDLL(os.environ['ARR']); L.arrange.restype=L.polish.restype=ctypes.c_double
C=np.abs(np.cos(np.arange(F)[:,None]*np.pi/F-np.arange(Q)*np.pi/Q))      # C[i,k]: h at fine step i of the unit segment at k
idx=np.concatenate([(np.arange(N)*X-np.arange(F)[:,None])%F,(np.arange(F)[:,None]-np.arange(N)*X)%F])   # for each turn or flip g, where direction j of S lies on K
p_=lambda x:x.ctypes.data_as(ctypes.c_void_p)
def arrange(H,sec,seed):
    n=len(H);Hc=np.ascontiguousarray(H[:,::X//M]);H=np.ascontiguousarray(H);o=np.zeros(N);p=np.zeros(n,np.int32);s=ctypes.c_long();q=p.copy()
    L.arrange(n,N,M,p_(Hc),ctypes.c_double(sec),TH,seed,p_(o),p_(p),ctypes.byref(s)); f=(p>=N*M).astype(np.int32); c=((p%(N*M))*(X//M)).astype(np.int32)
    a=L.polish(n,N,X,p_(H),ctypes.c_double(sec/3),TH,seed,p_(c),p_(f),p_(o),p_(q)); return a,o,np.stack([q,f]),s.value
def start(g):
    k=g.integers(1,6);a=np.zeros(Q);a[g.integers(0,Q,k)]=g.random(k)+.05
    if g.random()<.3:a+=g.random()*a.sum()/Q
    return a
def escape(S,extra,g,n,secs=9):
    A=np.array(list(extra)+[start(g) for _ in range(n)]);l=np.zeros(len(A)); S=np.ascontiguousarray(S)
    L.escape(N,X,Q,p_(S),len(A),p_(A),p_(l),TH,ctypes.c_double(secs),int(g.integers(1<<30))); i=l.argsort(); return [(l[k],A[k]) for k in i if l[k]<9]
if __name__=='__main__':
    g=np.random.default_rng(SEED); t0=time.time()
    e=lambda *i:np.bincount(np.array(i)%Q,minlength=Q).astype(float)
    P=[e(0),np.ones(Q),e(0,Q//2)]; P=[a/(4*a.sum()) for a in P]; up=9; bestS=None
    if os.environ.get('IN'): z=np.load(os.environ['IN']); P=list(z['P']); bestS=z['bestS']; h=bestS; d=np.pi/N; up=(h*(np.roll(h,1)+np.roll(h,-1)-2*np.cos(d)*h)).sum()/np.sin(d)
    if os.environ.get('CHECK'):
        w,b=[float(x) for x in os.environ['CHECK'].split(',')]; t=np.arange(N)*np.pi/N; S=np.abs(w/2*np.cos(t))+np.abs(b/2*np.sin(t))
        print('box',w,b,'least length of an escaping curve %.6f'%escape(S,P,g,ST)[0][0]); sys.exit()
    if 1:
        for r in range(R):
            lo,S,pos,s=arrange(np.array([C@a for a in P]),SEC,SEED*1000+r); E=escape(S,P[-6:],g,ST,2*SEC); lam=E[0][0]
            if lo/lam**2<up: up=lo/lam**2;bestS=S/lam
            new=[]
            for l,a in E:
                a=a/(4*a.sum());h=C@a
                if l<1-1e-6 and all(np.abs(h[(np.arange(F)*s+np.arange(0,F,8)[:,None])%F]-C@b).max(1).min()>2e-3 for b in new for s in (1,-1)): new.append(a)
                if len(new)==4: break
            print('%3d curves %2d below %.6f (%d starts) scale (%d)  %.6f above %.6f best %.6f gap %.6f %4.0fs'%(r,len(P),lo,s,len(E),lam,lo/lam**2,up,up-lo,time.time()-t0),flush=True)
            np.savez(os.environ.get('OUT','/dev/null'),P=np.array(P),S=S,bestS=bestS,pos=pos)
            if not new: print('no curve escapes'); break
            P+=new

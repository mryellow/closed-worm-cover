"""The best shape of a file of centred.py against fresh starts. recheck.py FILE STARTS SECONDS THREADS SEED, with the same ARR."""
import sys,numpy as np; f,n,s,th,seed=sys.argv[1:6]; sys.argv=['x','60','4','1','1',n,th,seed]
import centred as c
S=np.load(f)['bestS']; h=S; d=np.pi/60; A=(h*(np.roll(h,1)+np.roll(h,-1)-2*np.cos(d)*h)).sum()/np.sin(d); E=c.escape(S,[],np.random.default_rng(int(seed)),int(n),float(s))
print('area %.6f, %d curves with a centre, least length %.6f, so at best %.6f; next'%(A,len(E),E[0][0],A/E[0][0]**2),*['%.5f'%e[0] for e in E[1:8]])

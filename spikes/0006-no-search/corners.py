"""Writes the curves of a file of centred.py as corners for release.cpp. corners.py IN.npz OUT"""
import sys,numpy as np
z=np.load(sys.argv[1]);P=z['P'];pos=z['pos'];n=pos.shape[1];Q=P.shape[1];F=60*32;o=[str(n)]
for a,(p,f) in zip(P[:n],pos.T):
    k=np.flatnonzero(a>1e-7);t=k*np.pi/Q;e=np.stack([np.cos(t),np.sin(t)],1)*a[k][:,None]; v=-e.sum(0);V=[]
    for s in list(2*e)+list(-2*e): V.append(v);v=v+s
    # h_K(j-t) at direction j: turned by t. With a flip h_K(-(j-t)).
    o.append('%d %.12f %d'%(len(V),p*np.pi/F,f)); o+=['%.12f %.12f'%tuple(x) for x in V]
open(sys.argv[2],'w').write('\n'.join(o))

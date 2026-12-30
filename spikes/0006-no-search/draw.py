"""Draws curves at their places, and finds the hull's area again by its own code. draw.py CURVES PLACES OUT.svg"""
import sys
from math import *
t=open(sys.argv[1]).read().split(); n=int(t[0]); i=1; K=[]
for _ in range(n):
    m=int(t[i]); i+=3; K.append([(float(t[i+2*j]),float(t[i+2*j+1])) for j in range(m)]); i+=2*m
pl=[l.split() for l in open(sys.argv[2])]; assert len(pl)==n and i==len(t)
def put(k,p):
    a,x,y=map(float,p[:3]); s=-1 if p[3]=='1' else 1; return [(x+cos(a)*u-sin(a)*s*v,y+sin(a)*u+cos(a)*s*v) for u,v in k]
Z=[put(k,p) for k,p in zip(K,pl)]
for k in K: assert abs(sum(dist(k[j-1],k[j]) for j in range(len(k)))-1)<1e-6   # each has length 1
def hull(P):   # gift wrapping
    P=list(set(P)); h=[min(P)]
    while True:
        c=h[-1]; b=None
        for q in P:
            if q==c: continue
            z=1 if b is None else (b[0]-c[0])*(q[1]-c[1])-(b[1]-c[1])*(q[0]-c[0])
            if b is None or z<0 or (z==0 and dist(c,q)>dist(c,b)): b=q
        if b==h[0]: return h
        h.append(b)
H=hull([p for z in Z for p in z]); A=sum(H[j-1][0]*H[j][1]-H[j-1][1]*H[j][0] for j in range(len(H)))/2
touch=[j for j,z in enumerate(Z) if set(z)&set(H)]; print('%d curves of length 1, area %.6f, %d corners, %d curves reach the outline'%(n,A,len(H),len(touch)))
xs=[p[0] for p in H]; ys=[p[1] for p in H]; W=1000; f=(W-80)/(max(xs)-min(xs)); T=100; Hh=int(T+f*(max(ys)-min(ys))+80)
S=lambda P:' '.join('%.2f,%.2f'%(40+f*(x-min(xs)),T+f*(max(ys)-y)) for x,y in P)
o=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d" font-family="Helvetica, Arial, sans-serif"><rect width="100%%" height="100%%" fill="#ffffff"/>'%(W,Hh,W,Hh),
 '<text x="40" y="44" font-size="28" font-weight="600" fill="#1f2933">%d closed curves of length 1, tightest arrangement found</text><text x="40" y="74" font-size="19" fill="#52606d">Blue: the circle. Orange: the segment. Shaded: the convex shape around all of them.</text>'%n,
 '<polygon points="%s" fill="#f2e3b3" fill-opacity="0.75"/>'%S(H)]
for j,z in enumerate(Z):
    if j>1: o.append('<polygon points="%s" fill="none" stroke="#52606d" stroke-opacity="0.45" stroke-width="1.2" stroke-linejoin="round"/>'%S(z))
o+=['<polygon points="%s" fill="none" stroke="#2563a8" stroke-width="3.5"/>'%S(Z[1]),'<polyline points="%s" fill="none" stroke="#c2410c" stroke-width="5" stroke-linecap="round"/>'%S(Z[0]),'<polygon points="%s" fill="none" stroke="#1f2933" stroke-width="4" stroke-linejoin="round"/>'%S(H),
 '<text x="500" y="%d" font-size="21" font-weight="600" text-anchor="middle" fill="#1f2933">Area ≈ %.5f. Found by random search: not a bound.</text></svg>'%(Hh-28,A)]
open(sys.argv[3],'w').write('\n'.join(o))

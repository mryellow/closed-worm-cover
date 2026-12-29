"""Writes geometry.svg: the five curves, and the placement of least hull area that the search found (spikes/0002-better-shapes)."""
from math import *
import os
r=1/(2*pi); Z=[0.06914651955848693,0.04249003825634182,0.032084769263840365,-0.015037947287552362,1.8242905561785068,0.005487077840974933,-0.004238958808522699,1.7476877598905227,0.01111795335733027,0.0006182162417487818,2.480074541716163]
def rect(w): a,b=w/2,.25-w/2; return [(a,b),(-a,b),(-a,-b),(a,-b)]
def put(v,x,y,t): return [(x+cos(t)*p-sin(t)*q,y+sin(t)*p+cos(t)*q) for p,q in v]
disc=[(r*cos(2*pi*i/2880),r*sin(2*pi*i/2880)) for i in range(2880)]
seg=put([(.25,0),(-.25,0)],Z[0],Z[1],0); W=[.1168,.1777,.25]; R=[put(rect(w),*Z[2+3*k:5+3*k]) for k,w in enumerate(W)]
def hull(p):
    p=sorted(p)
    def h(q):
        o=[]
        for c in q:
            while len(o)>1 and (o[-1][0]-o[-2][0])*(c[1]-o[-1][1])-(o[-1][1]-o[-2][1])*(c[0]-o[-1][0])<=0:o.pop()
            o.append(c)
        return o[:-1]
    return h(p)+h(p[::-1])
H=hull(disc+seg+sum(R,[])); area=sum(H[i-1][0]*H[i][1]-H[i-1][1]*H[i][0] for i in range(len(H)))/2
print(f"hull area {area:.6f}; x {min(p[0] for p in H):.3f}..{max(p[0] for p in H):.3f}, y {min(p[1] for p in H):.3f}..{max(p[1] for p in H):.3f}")
C=dict(circle='#2563a8',segment='#c2410c',r1='#0f7a5a',r2='#8a3ea8',square='#a16207'); o=[]
def poly(v,cx,cy,s,col,w=3,fill='none',op=1): o.append(f'<polygon points="{" ".join(f"{cx+s*x:.2f},{cy-s*y:.2f}" for x,y in v)}" fill="{fill}" fill-opacity="{op}" stroke="{col}" stroke-width="{w}" stroke-linejoin="round"/>')
def circ(cx,cy,s,w=3): o.append(f'<circle cx="{cx:.2f}" cy="{cy:.2f}" r="{s*r:.2f}" fill="none" stroke="{C["circle"]}" stroke-width="{w}"/>')
def line(a,b,cx,cy,s,w): o.append(f'<line x1="{cx+s*a[0]:.2f}" y1="{cy-s*a[1]:.2f}" x2="{cx+s*b[0]:.2f}" y2="{cy-s*b[1]:.2f}" stroke="{C["segment"]}" stroke-width="{w}" stroke-linecap="round"/>')
def text(x,y,t,size=22,col='#1f2933',anchor='start',weight=400): o.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{col}" text-anchor="{anchor}" font-weight="{weight}">{t}</text>')
text(60,72,'Five closed curves, each of length 1',30,weight=600); text(860,72,'The tightest arrangement found',30,weight=600); text(860,102,'drawn at 2.3 times the scale',19,'#52606d')
s=560; circ(190,260,s); line((-.25,0),(.25,0),510,260,s,5)
text(190,400,'circle',22,C['circle'],'middle',600); text(510,400,'segment, there and back',22,C['segment'],'middle',600)
for x,w,k,n in((150,.1168,'r1','0.1168 × 0.3832'),(375,.1777,'r2','0.1777 × 0.3223'),(610,.25,'square','0.25 × 0.25')):
    poly(rect(w),x,590,s,C[k]); text(x,740,'square' if k=='square' else 'rectangle',22,C[k],'middle',600); text(x,768,n,20,'#52606d','middle')
s=1290; X=1180-s*(min(p[0] for p in H)+max(p[0] for p in H))/2; Y=425+s*(min(p[1] for p in H)+max(p[1] for p in H))/2
poly(H,X,Y,s,'#1f2933',4,'#f2e3b3',.75); circ(X,Y,s)
for v,k in zip(R,('r1','r2','square')): poly(v,X,Y,s,C[k])
line(*seg,X,Y,s,5)
text(1180,740,'Shaded: the convex shape around all five, area ≈ 0.1024',22,anchor='middle',weight=600)
text(1180,770,'No arrangement gets below 0.1023, so no convex cover can.',20,'#52606d','middle')
svg=f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1600 810" width="1600" height="810" font-family="Helvetica, Arial, sans-serif"><rect width="1600" height="810" fill="#ffffff"/><line x1="780" y1="50" x2="780" y2="770" stroke="#d5dbe1" stroke-width="1.5"/>{"".join(o)}</svg>'
open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'geometry.svg'),'w').write(svg)

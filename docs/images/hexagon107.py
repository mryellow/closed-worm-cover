"""Writes hexagon107.svg: the hexagon that `lean/` proves to be a cover of area less than 0.107, with five curves in it, and how it is cut from a parallelogram. The numbers are read from the Lean file."""
from math import *
from itertools import combinations
import os, re, sys
D=os.path.dirname(os.path.abspath(__file__)); src=open(os.path.join(D,'../../lean/FiveCircuits/Const.lean')).read()
W1,W2,LO,HI=(int(re.search(rf'def {n} : Nat := (\d+)',src)[1])/2**40 for n in ('W1','W2','dCut','cCut'))
u=lambda d:(cos(radians(d)),sin(radians(d))); neg=lambda v:(-v[0],-v[1]); a,b,k,m=u(0),u(87.5),u(50),u(37.5)    # docs/0012 §3: 560, 320 and 240 steps of π/1152
N=[a,k,b,neg(a),neg(m),neg(b)]; c=[W1,HI,W2,0,-LO,0]    # the edges in order: n · z ≤ c
def meet(m,p,n,q): d=m[0]*n[1]-m[1]*n[0]; return ((p*n[1]-q*m[1])/d,(m[0]*q-n[0]*p)/d)
P=[meet(N[j],c[j],N[(j+1)%6],c[(j+1)%6]) for j in range(6)]; U=[meet(a,0,b,0),meet(a,W1,b,0),meet(a,W1,b,W2),meet(a,0,b,W2)]
def area(v): return sum(v[i-1][0]*v[i][1]-v[i-1][1]*v[i][0] for i in range(len(v)))/2
for z in P: assert all(n[0]*z[0]+n[1]*z[1]<=q+1e-12 for n,q in zip(N,c))
assert .10699<area(P)<.107
def room(v,r=0): return min(q-r-max(n[0]*x+n[1]*y for x,y in v) for n,q in zip(N,c))    # the least distance to an edge, negative if outside
def turned(v,t): return [(cos(t)*x-sin(t)*y,sin(t)*x+cos(t)*y) for x,y in v]
def det(m): return sum(m[0][i]*(m[1][(i+1)%3]*m[2][(i+2)%3]-m[1][(i+2)%3]*m[2][(i+1)%3]) for i in range(3))
rows=[(*n,1) for n in N]; triples=[(T,det([rows[j] for j in T])) for T in combinations(range(6),3)]; triples=[(T,d) for T,d in triples if abs(d)>1e-9]
def place(v,turns,r=0):
    """The turn and shift with the most room: for each turn, the best shift touches three edges at the same distance."""
    best=(-9,)
    for t in turns:
        w=turned(v,t); e=[q-r-max(n[0]*x+n[1]*y for x,y in w) for n,q in zip(N,c)]
        for T,d in triples:
            x,y=(det([[e[j] if i==h else rows[j][i] for i in range(3)] for j in T])/d for h in (0,1)); s=[(p+x,q+y) for p,q in w]; g=room(s,r)
            if g>best[0]: best=(g,s)
    return best
size=float(os.environ.get('SIZE',1)); r=1/(2*pi); rect=lambda w:[(w/2,.25-w/2),(-w/2,.25-w/2),(-w/2,w/2-.25),(w/2,w/2-.25)]
curves=dict(segment=[(.25,0),(-.25,0)],r1=rect(.1168),r2=rect(.1777),square=rect(.25)); put=dict(circle=place([(0,0)],[0],size*r))
for n,v in curves.items(): put[n]=place([(size*x,size*y) for x,y in v],[pi*i/720 for i in range(720)])
for n,(g,_) in put.items():
    print(f'{n}: room {g:.2e}')
    if g<=0: sys.exit(f'{n} is not inside the hexagon')
assert len(put)==5; big,small=area([P[0],U[2],P[1]]),area([P[3],U[0],P[4]]); assert abs(area(U)-big-small-area(P))<1e-12
print(f'parallelogram {area(U):.6f}, corners {big:.6f} and {small:.6f}, hexagon {area(P):.7f}')
C=dict(circle='#2563a8',segment='#c2410c',r1='#0f7a5a',r2='#8a3ea8',square='#a16207'); INK='#1f2933'; GREY='#52606d'; RED='#b3261e'; PALE='#f2e3b3'; o=[]
def poly(v,at,s,col,w=3,fill='none',more=''): o.append(f'<polygon points="{" ".join(f"{at[0]+s*x:.2f},{at[1]-s*y:.2f}" for x,y in v)}" fill="{fill}" stroke="{col}" stroke-width="{w}" stroke-linejoin="round" {more}/>')
def text(x,y,t,size=22,col=INK,anchor='middle',weight=400,more=''): o.append(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{col}" text-anchor="{anchor}" font-weight="{weight}" {more}>{t}</text>')
s=1290; mx=(min(p[0] for p in U)+max(p[0] for p in U))/2; my=(min(p[1] for p in U)+max(p[1] for p in U))/2
A,B=((x-s*mx,390+s*my) for x in (400,1180)); on=lambda q:(B[0]+s*q[0],B[1]-s*q[1])
text(60,72,'A cover of area less than 0.107',30,anchor='start',weight=600); text(840,72,'How it is made',30,anchor='start',weight=600)
text(60,102,'with five of the curves that it holds',19,GREY,'start'); text(840,102,'a parallelogram with two opposite corners cut, by lines that are not parallel',19,GREY,'start')
poly(P,A,s,INK,4,PALE)
for n in ('square','r2','r1','segment'): poly(put[n][1],A,s,C[n],5 if n=='segment' else 3)
x,y=put['circle'][1][0]; o.append(f'<circle cx="{A[0]+s*x:.2f}" cy="{A[1]-s*y:.2f}" r="{s*r:.2f}" fill="none" stroke="{C["circle"]}" stroke-width="3"/>')
for x,n,t in ((130,'circle','circle'),(255,'segment','segment'),(385,'r1','rectangle'),(525,'r2','rectangle'),(660,'square','square')): text(x,690,t,22,C[n],weight=600)
text(400,735,'Every closed curve of length 1 fits, not only these five.',22,weight=600); text(400,767,'Proved in Lean. The curves may be moved, turned and flipped.',20,GREY)
poly([P[0],U[2],P[1]],B,s,RED,2.5,'#f8dcd9','stroke-dasharray="9 7"'); poly([P[3],U[0],P[4]],B,s,RED,2.5,'#f8dcd9','stroke-dasharray="9 7"'); poly(P,B,s,INK,4,PALE)
def across(p,n,w,label,off,anchor='middle'):
    """The width of a strip: an arrow from p along the unit normal n."""
    f,t=on(p),on((p[0]+w*n[0],p[1]+w*n[1])); o.append(f'<line x1="{f[0]:.1f}" y1="{f[1]:.1f}" x2="{t[0]:.1f}" y2="{t[1]:.1f}" stroke="{GREY}" stroke-width="2.5" marker-start="url(#m)" marker-end="url(#m)"/>')
    text((f[0]+t[0])/2+off[0],(f[1]+t[1])/2+off[1],label,21,GREY,anchor,600)
o.append(f'<marker id="m" viewBox="0 0 10 10" refX="9.5" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse"><path d="M0,0.8L10,5L0,9.2z" fill="{GREY}"/></marker>')
across((0,.075),a,W1,f'{W1:.4f}',(105,30)); q=meet(b,0,a,.085); across(q,b,W2,f'{W2:.4f}',(-14,-80),'end')
across(U[0],k,HI,f'{HI:.4f}',(50,-20),'start'); across(U[0],m,LO,f'{LO:.4f}',(-8,58),'middle')    # how far each cut is from the lower left corner
v=on(U[1]); R=46; e1,e2=(v[0],v[1]-R),(v[0]-R*sin(radians(87.5)),v[1]-R*cos(radians(87.5))); inner=degrees(acos(((U[0][0]-U[1][0])*0+(U[0][1]-U[1][1])*1)/dist(U[0],U[1]))); assert abs(inner-87.5)<1e-9
o.append(f'<path d="M{e1[0]:.1f},{e1[1]:.1f}A{R},{R} 0 0 0 {e2[0]:.1f},{e2[1]:.1f}" fill="none" stroke="{GREY}" stroke-width="2.5"/>'); text(v[0]-62,v[1]-42,'87.5°',21,GREY,'end',600)
text(on(U[2])[0]+16,on(U[2])[1]+22,f'cut off: {big:.4f}',21,RED,'start',600); text(on(U[0])[0]-14,on(U[0])[1]-6,f'cut off: {small:.4f}',21,RED,'end',600)
text(1180,735,f'{area(U):.4f} − {big:.4f} − {small:.4f} ≈ {area(P):.5f}',22,weight=600); text(1180,767,'Rounded. Grey: the two widths, and how far each cut is from the lower left corner.',20,GREY)
svg=f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1600 810" width="1600" height="810" font-family="Helvetica, Arial, sans-serif"><rect width="1600" height="810" fill="#ffffff"/><line x1="780" y1="50" x2="780" y2="770" stroke="#d5dbe1" stroke-width="1.5"/>{"".join(o)}</svg>'
open(os.path.join(D,'hexagon107.svg'),'w').write(svg)

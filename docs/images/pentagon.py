"""Writes pentagon.svg: the pentagon that `lean/` proves to be a cover, with five curves in it, and the smaller one of spikes/0005-cover-loop. The numbers are read from the Lean files."""
from math import *
from itertools import combinations
import os, re, sys
D=os.path.dirname(os.path.abspath(__file__)); L=os.path.join(D,'../../lean/SmallCover/')
def ints(f,name): return [int(t) for t in re.search(r'def '+name+r' : Fin 5 → ℤ := !\[(.*?)\]',open(L+f).read())[1].split(',')]
N=list(zip(ints('Shift.lean','nx'),ints('Shift.lean','ny'))); G=10000/10328473600; c=[v*G for v in ints('Sound.lean','cc')]; assert len(N)==len(c)==5
def meet(j,k): d=N[j][0]*N[k][1]-N[j][1]*N[k][0]; return ((c[j]*N[k][1]-c[k]*N[j][1])/d,(N[j][0]*c[k]-N[k][0]*c[j])/d)
P=[meet(j,(j+1)%5) for j in range(5)]
def area(v): return sum(v[i-1][0]*v[i][1]-v[i-1][1]*v[i][0] for i in range(len(v)))/2
K=.985/.995; Q=[(K*x,K*y) for x,y in P]    # the goals of the two trees
assert .10995<area(P)<.10996 and .10775<area(Q)<.107752
def room(v): return min((c[j]-max(a*x+b*y for x,y in v))/hypot(a,b) for j,(a,b) in enumerate(N))    # the least distance to an edge, negative if outside
def turned(v,t): return [(cos(t)*x-sin(t)*y,sin(t)*x+cos(t)*y) for x,y in v]
def det(m): return sum(m[0][i]*(m[1][(i+1)%3]*m[2][(i+2)%3]-m[1][(i+2)%3]*m[2][(i+1)%3]) for i in range(3))
def place(v,turns):
    """The turn and shift with the most room: for each turn, the best shift touches three edges at the same distance."""
    best=(-9,)
    for t in turns:
        w=turned(v,t); rows=[(a,b,hypot(a,b)) for a,b in N]; e=[c[j]-max(a*x+b*y for x,y in w) for j,(a,b) in enumerate(N)]
        for T in combinations(range(5),3):
            m=[rows[j] for j in T]; d=det(m)
            if abs(d)<1: continue
            x,y=(det([[e[j] if i==k else rows[j][i] for i in range(3)] for j in T])/d for k in (0,1)); s=[(p+x,q+y) for p,q in w]; g=room(s)
            if g>best[0]: best=(g,s,(x,y))
    return best
r=1/(2*pi); rect=lambda w:[(w/2,.25-w/2),(-w/2,.25-w/2),(-w/2,w/2-.25),(w/2,w/2-.25)]
disc=[(r/cos(pi/720)*cos(2*pi*i/720),r/cos(pi/720)*sin(2*pi*i/720)) for i in range(720)]    # a polygon around the circle
curves=dict(circle=disc,segment=[(.25,0),(-.25,0)],r1=rect(.1168),r2=rect(.1777),square=rect(.25)); put={}
for k,v in curves.items():
    size=float(os.environ.get('SIZE',1)); put[k]=place([(size*x,size*y) for x,y in v],[0] if k=='circle' else [pi*i/720 for i in range(720)]); print(f'{k}: room {put[k][0]:.5f}')
    if room(put[k][1])<1e-6: sys.exit(f'{k} is not inside the pentagon')
assert len(put)==5; print(f'areas {area(P):.6f} and {area(Q):.6f}')
C=dict(circle='#2563a8',segment='#c2410c',r1='#0f7a5a',r2='#8a3ea8',square='#a16207'); INK='#1f2933'; GREY='#52606d'; RED='#b3261e'; o=[]
def poly(v,at,s,col,w=3,fill='none',more=''): o.append(f'<polygon points="{" ".join(f"{at[0]+s*x:.2f},{at[1]-s*y:.2f}" for x,y in v)}" fill="{fill}" stroke="{col}" stroke-width="{w}" stroke-linejoin="round" {more}/>')
def text(x,y,t,size=22,col=INK,anchor='middle',weight=400): o.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{col}" text-anchor="{anchor}" font-weight="{weight}">{t}</text>')
s=1290; mx=(min(p[0] for p in P)+max(p[0] for p in P))/2; my=(min(p[1] for p in P)+max(p[1] for p in P))/2
def at(x): return (x-s*mx,390+s*my)
A,B=at(400),at(1180); PALE='#f2e3b3'
text(60,72,'A cover of area less than 0.10996',30,anchor='start',weight=600); text(840,72,'A smaller one',30,anchor='start',weight=600)
text(60,102,'with five of the curves that it holds',19,GREY,'start'); text(840,102,'the same shape, 1% smaller in length and 2% in area',19,GREY,'start')
poly(P,A,s,INK,4,PALE)
for k in ('square','r2','r1','segment'): poly(put[k][1],A,s,C[k],5 if k=='segment' else 3)
x,y=put['circle'][2]; o.append(f'<circle cx="{A[0]+s*x:.2f}" cy="{A[1]-s*y:.2f}" r="{s*r:.2f}" fill="none" stroke="{C["circle"]}" stroke-width="3"/>')
for x,k,n in ((130,'circle','circle'),(255,'segment','segment'),(385,'r1','rectangle'),(525,'r2','rectangle'),(660,'square','square')): text(x,690,n,22,C[k],weight=600)
text(400,735,'Every closed curve of length 1 fits, not only these five.',22,weight=600); text(400,767,'Proved in Lean. The curves may be moved, turned and flipped.',20,GREY)
poly(P,B,s,INK,2.5,PALE); poly(Q,B,s,RED,2.5)
F=max(P,key=lambda p:p[0]); f=(B[0]+s*F[0],B[1]-s*F[1]); Z=9; R=95; z=(1455,205); lens=(z[0]+R*.55-Z*s*F[0],z[1]+Z*s*F[1])
o.append(f'<circle cx="{f[0]-6:.1f}" cy="{f[1]:.1f}" r="16" fill="none" stroke="{GREY}" stroke-width="2"/><line x1="{f[0]-6:.1f}" y1="{f[1]-16:.1f}" x2="{z[0]}" y2="{z[1]+R}" stroke="{GREY}" stroke-width="2"/>')
o.append(f'<clipPath id="lens"><circle cx="{z[0]}" cy="{z[1]}" r="{R}"/></clipPath><circle cx="{z[0]}" cy="{z[1]}" r="{R}" fill="#ffffff"/><g clip-path="url(#lens)">'); poly(P,lens,Z*s,INK,3,PALE); poly(Q,lens,Z*s,RED,3)
o.append(f'</g><circle cx="{z[0]}" cy="{z[1]}" r="{R}" fill="none" stroke="{GREY}" stroke-width="2"/>'); text(z[0]-R-14,z[1]-50,f'{Z} times larger',19,GREY,'end')
text(980,690,'less than 0.10996',22,INK,weight=600); text(1370,690,'at most 0.107752',22,RED,weight=600)
text(1180,735,'The smaller one is not proved in Lean.',22,weight=600); text(1180,767,'Its argument has not been read by a mathematician yet.',20,GREY)
svg=f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1600 810" width="1600" height="810" font-family="Helvetica, Arial, sans-serif"><rect width="1600" height="810" fill="#ffffff"/><line x1="780" y1="50" x2="780" y2="770" stroke="#d5dbe1" stroke-width="1.5"/>{"".join(o)}</svg>'
open(os.path.join(D,'pentagon.svg'),'w').write(svg)

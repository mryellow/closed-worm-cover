"""Writes families.svg: the least triangle, the least rectangle, and the least rectangle with one corner cut at 45°, each with the curves that decide its area. All three are at one scale."""
from math import *
import os, sys
r=1/(2*pi); a=1/pi; b=sqrt(1/4-1/pi**2); g=float(os.environ.get('LEG',a+b-(2+sqrt(2))*r)); h=r*sqrt(3)    # g: the legs of the cut, docs/0007
tri=[(-h,-r),(h,-r),(0,2*r)]; box=[(0,0),(b,0),(b,a),(0,a)]; cut=[(0,0),(b,0),(b,a-g),(b-g,a),(0,a)]
def area(v): return sum(v[i-1][0]*v[i][1]-v[i-1][1]*v[i][0] for i in range(len(v)))/2
def room(v,p): return min(((v[i][0]-v[i-1][0])*(p[1]-v[i-1][1])-(v[i][1]-v[i-1][1])*(p[0]-v[i-1][0]))/dist(v[i],v[i-1]) for i in range(len(v)))    # the least distance from p to an edge
seg=[(b,0),(0,a)]; shapes=[('Triangle',tri,(0,0),None,'the circle decides',3*sqrt(3)/(4*pi**2),'Eggleston, 1957'),('Rectangle',box,(b/2,r),seg,'the circle and the segment decide',.12274,'Schaer and Wetzel, 1972'),
    ('Rectangle, one corner cut at 45°',cut,(r,r),seg,'the circle and the segment decide',.109855,'this repo, not yet read by a mathematician')]
assert abs(dist(*seg)-.5)<1e-12 and len(shapes)==3
for n,v,p,l,_,want,_ in shapes:
    print(f'{n}: area {area(v):.7f}, room of the circle {room(v,p)-r:.1e}')
    if abs(area(v)-want)>5e-6: sys.exit(f'{n}: not the area {want}')
    if abs(room(v,p)-r)>1e-12: sys.exit(f'{n}: the circle does not touch, or does not fit')
    if l and min(room(v,q) for q in l)<-1e-12: sys.exit(f'{n}: the segment does not fit')
INK='#1f2933'; GREY='#52606d'; BLUE='#2563a8'; ORANGE='#c2410c'; s=790; o=[]
def text(x,y,t,size=22,col=INK,weight=400): o.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{col}" text-anchor="middle" font-weight="{weight}">{t}</text>')
for X,(n,v,p,l,why,_,who) in zip((280,800,1320),shapes):
    x0=X-s*(min(q[0] for q in v)+max(q[0] for q in v))/2; y0=490+s*min(q[1] for q in v); at=lambda q:f'{x0+s*q[0]:.2f},{y0-s*q[1]:.2f}'
    text(X,64,n,27,weight=600); o.append(f'<polygon points="{" ".join(map(at,v))}" fill="#f2e3b3" stroke="{INK}" stroke-width="4" stroke-linejoin="round"/>')
    if v is cut: o.append(f'<polyline points="{at(cut[2])} {at(box[2])} {at(cut[3])}" fill="none" stroke="{GREY}" stroke-width="2" stroke-dasharray="8 6"/>')
    if l: o.append(f'<polyline points="{at(l[0])} {at(l[1])}" stroke="{ORANGE}" stroke-width="5" stroke-linecap="round"/>')
    x,y=at(p).split(','); o.append(f'<circle cx="{x}" cy="{y}" r="{s*r:.2f}" fill="none" stroke="{BLUE}" stroke-width="3.5"/>')
    text(X,545,f'area ≈ {area(v):.{6 if v is cut else 5}f}',25,weight=600); text(X,580,why,21,GREY); text(X,610,who,19,GREY)
o+=[f'<line x1="{x}" y1="40" x2="{x}" y2="615" stroke="#d5dbe1" stroke-width="1.5"/>' for x in (540,1060)]
svg=f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1600 640" width="1600" height="640" font-family="Helvetica, Arial, sans-serif"><rect width="1600" height="640" fill="#ffffff"/>{"".join(o)}</svg>'
open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'families.svg'),'w').write(svg)

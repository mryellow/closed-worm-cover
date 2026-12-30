# Near-proof that the cut square (sides 1/5 and 1/20 alternating, 45-degree turns, perimeter 1) does not fit in shape.txt:
# for every grid angle a dual multiplier gives an UPPER bound on scale; a Lipschitz constant covers the gaps.
from math import *
from itertools import combinations
V=[tuple(map(float,q.split(','))) for q in open('shape.txt').read().split()[2:]]
n=len(V);cx=sum(p[0] for p in V)/n;cy=sum(p[1] for p in V)/n;V=[(x-cx,y-cy) for x,y in V]
if sum(V[i][0]*V[(i+1)%n][1]-V[i][1]*V[(i+1)%n][0] for i in range(n))<0:V.reverse()
nb=[]
for i in range(n):
    (a,b),(c,d)=V[i],V[(i+1)%n];l=hypot(c-a,d-b);u=((d-b)/l,(a-c)/l);nb.append((u,u[0]*a+u[1]*b));assert all(u[0]*x+u[1]*y<=nb[-1][1]+1e-9 for x,y in V)
X=lambda p,q:p[0]*q[1]-p[1]*q[0]
D=[]
for i,j,k in combinations(range(n),3):
    m=[X(nb[j][0],nb[k][0]),X(nb[k][0],nb[i][0]),X(nb[i][0],nb[j][0])]
    if all(x<0 for x in m):m=[-x for x in m]
    if min(m)>1e-9:
        s=sum(w*nb[t][1] for w,t in zip(m,(i,j,k)));D.append([(w/s,t) for w,t in zip(m,(i,j,k))])
h=.1+.05/sqrt(2)
K=[(.1,h),(h,.1),(h,-.1),(.1,-h),(-.1,-h),(-h,-.1),(-h,.1),(-.1,h)]
print('perimeter',sum(dist(K[i],K[i-1]) for i in range(8)))
R=max(hypot(*p) for p in K);L=R*max(sum(w for w,_ in d) for d in D)
# K is symmetric under quarter turns and mirror, so angles 0..90 without flip cover all placements
N=20000;step=(pi/2)/N;g=9
for q in range(N+1):
    t=q*step;c,s=cos(t),sin(t);P=[(c*x-s*y,s*x+c*y) for x,y in K]
    H=[max(u[0]*x+u[1]*y for x,y in P) for u,_ in nb]
    g=min(g,max(sum(w*H[i] for w,i in d) for d in D))
print('grid scale %.9f  Lipschitz %.3f  bound valid for all angles: scale <= %.9f'%(1/g,L,1/(g-L*step/2)))

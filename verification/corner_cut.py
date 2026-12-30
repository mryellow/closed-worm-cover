"""The inequalities of docs/0007 on random curves and numbers, and its constants. corner_cut.py [fault]: every one is planted wrong, and each has to show.
Floating point: evidence, not proof."""
import sys
from math import *
from random import *
fault=len(sys.argv)>1; seed(1); a=1/pi; b=sqrt(.25-a*a); N=40000; bad=dict.fromkeys(('diagonal','cut','step 2','two places','constants'),0); n=0
d=sqrt(5)/2-(1+sqrt(2))*a; B=degrees(asin(d/b))-45; f=lambda S:1/tan(radians(S))+sin(radians(S/2))/2-b/a
bad['constants']=sum(not x for x in (d<.34957, d/b<.90658, degrees(asin(a/b))<55.65, B<20.04, f(44.35)>0, f(40.08)>0, f(44.36 if fault else 44.35)>0))
for _ in range(N):
    s=[(uniform(0,pi),random()**3) for _ in range(randint(1,7))]; L=4*sum(l for _,l in s); x=uniform(0,pi); q=pi/4   # a curve of length 1, as a sum of segments
    w=lambda x:sum(2*l/L*abs(cos(x-t)) for t,l in s)
    bad['diagonal']+=w(x)**2+w(x+2*q)**2>.25*(1-.1*fault)+1e-12
    bad['cut']+=(w(x)+w(x+2*q))/sqrt(2)+w(x+q)+w(x-q)>sqrt(5)/2*(1-.02*fault)+1e-12
    g=[uniform(-1,1) for _ in range(4)]; k=2.5 if fault else sqrt(2)
    if all(g[i]>0 or g[i]+g[(i+2)%4]+k*min(g[i-1],g[(i+1)%4])>0 for i in range(4)): n+=1; bad['step 2']+=sum(g)<=0
    A,C=uniform(.01,.7),uniform(.01,.7); S=A+C; v=[(a*sin(A)/sin(S),C),(a*sin(C)/sin(S),-A),(b,pi/2)]
    m=max(hypot(sum(e*c*cos(t) for e,(c,t) in zip(z,v)),sum(e*c*sin(t) for e,(c,t) in zip(z,v)))**2 for z in ((1,1,1),(1,-1,1),(1,1,-1),(1,-1,-1)))
    bad['two places']+=abs(m-.25-max(0,4*a*sin(A)*sin(C)/sin(S)*(b-a/tan(S)*(1+fault))))>1e-12
area=lambda p,q:p*q-max(0,min(p,p+q-(2+sqrt(2))/(2*pi)))**2/2
least=min(area(p,max(p,sqrt(max(0,.25-p*p)))+k/500) for p in [a+i/2000 for i in range(600)] for k in range(200))
print('%d curves, %d sets of four compared; failures:'%(N,n),bad,'; least area over 120,000 boxes %.7f'%least)
ok=n>5000 and (all(bad.values()) if fault else not any(bad.values()) and abs(least-.1098551)<1e-7)
print(('every fault shows' if fault else 'holds') if ok else 'FAILED'); sys.exit(not ok)

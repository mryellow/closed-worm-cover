"""gen.py <certificate> <every nth closed box>: Check.lean with its tables, and Time.lean with the boxes to time."""
import sys, math, fractions
L=1<<20; r=166886
def t(x): return int(x+math.copysign(1e-7,x))
D=[(t(r*math.cos(2*math.pi*i/96)),t(r*math.sin(2*math.pi*i/96))) for i in range(96)]
assert all(x*x+y*y<=r*r for x,y in D) and all((y>=0)==(i<=48) for i,(x,y) in enumerate(D))
S=[0]
for i in range(192): (a,b),(c,d)=D[i%96],D[(i+1)%96]; assert a*d-b*c>0; S.append(S[-1]+a*d-b*c)
pack=lambda v,k: sum(x<<(k*i) for i,x in enumerate(v))
s=open('Check.lean').read()
T=-((-2*1004*L*L*65536)//10000)
for k,v in dict(TABX=pack([x+524288 for x,_ in D],20),TABY=pack([y+524288 for _,y in D],20),TABS=pack(S,40),TARGET=T).items(): s=s.replace(':= '+k+'\n',f':= {v}\n')
open('Check.lean','w').write(s)
def items(v):
    v=[x if x<96 else 96+x-100 if x<200 else 98+x-200 for x in v]; n=len(v)
    return [x for i,x in enumerate(v) if not(x<96 and v[i-1]==(x-1)%96 and v[(i+1)%n]==(x+1)%96)]
ls=open(sys.argv[1]).read().split('\n'); a,u1,u2=map(int,ls[0].split()); st=[([u1//2,u1//2,0,0,0],[u1//2,u1//2,u2,u2,L])]; out=[]
for l in ls[1:]:
    if not l: continue
    c,h=st.pop(); w=l.split()
    if w[0]=='s':
        j=int(w[1]); assert h[j]%2==0; g=h[:]; g[j]//=2; p=c[:]; q=c[:]; p[j]-=g[j]; q[j]+=g[j]; st+=[(q,g),(p,g)]
    else:
        v=list(map(int,w[2:])); P=[]
        for _ in range(int(w[1])): k,n=v[:2]; P.append((k,items(v[2:2+n]))); v=v[2+n:]
        assert not v; out.append((c+h,P))
assert not st; pick=out[::int(sys.argv[2])]
print(len(out),'closed boxes;',len(pick),'picked;',sum(len(q) for _,P in out for _,q in P)/len(out),'items a box; longest',max(len(q) for _,P in out for _,q in P))
z=lambda x: f'({x})' if x<0 else str(x)
with open('Time.lean','w') as f:
    f.write('module\npublic import Check\nnamespace Worm\ndef some_boxes : List (Bx × List (Nat × List Nat)) := [\n'+',\n'.join(f'(⟨{", ".join(map(str,b))}⟩, {[(k,q) for k,q in P]})' for b,P in pick)+']\n#eval all some_boxes\n#eval some_boxes.length\nset_option maxRecDepth 100000 in\nset_option profiler true in\ntheorem ok : all some_boxes = true := by decide +kernel\n#print axioms ok\nend Worm\n')

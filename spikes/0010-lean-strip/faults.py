#!/usr/bin/env python3
"""faults.py HEAD TREE [LEAF]: planted faults in one real leaf, for the kernel. It has to find each one false, and to accept the leaf as it stands. With no LEAF: the one with the least room of every seventh. Needs lean/Const.olean and Leaf.olean."""
import copy,os,re,subprocess,sys
from whole import *
from gen import lean,const
o=Shape(sys.argv[1]); here=os.path.dirname(os.path.abspath(__file__)); W=list(walk(o,sys.argv[2]))
if len(sys.argv)>3: at=int(sys.argv[3])
else: at=min(((check(o,p,convert(o,p,it)),i) for i,(p,it) in enumerate(W) if i%7==0 and any(t[:5]=='r,-1,' for t in it)))[1]
p,it=W[at]; l=convert(o,p,it); assert check(o,p,l)>0; asis=lean(p,l); T=[]                       # (name, what must come out, leaf)
def put(n,s,want='false'): assert want=='true' or s!=asis,n; T.append((n,want,s))
def edit(n,part,i,f): m=copy.deepcopy(l); m[part][i]=f(m[part][i]); put(n,lean(p,m)); small(n,m)
def small(n,m):
    """a changed weight has to cost more than the room of the leaf, or the changed leaf is as true as the leaf"""
    if n in('row-less','row-more','place-less','place-more','convexity'): assert check(o,p,m)<=0,'%s is no fault: the leaf has room for it'%n
put('asis',asis,'true')
room=check(o,p,l); assert room<P*M//50                                # a change of a weight is 10%, and small() asserts that it costs more than the room
up=lambda q:(*q[:-1],q[-1]*11//10); dn=lambda q:(*q[:-1],q[-1]*9//10)
plus=[i for i,r in enumerate(l[0]) if r[0]!=31 and r[1]==0]; ends=[i for i,r in enumerate(l[0]) if r[0]==31]; no=[i for i,r in enumerate(l[0]) if r[0]!=31 and r[1]>0]; big=lambda I:max(I,key=lambda i:l[0][i][-1])
edit('row-less',0,big(plus),dn); edit('row-more',0,big(plus),up); edit('row-none',0,big(plus),lambda q:(*q[:-1],0))
if ends: edit('end-more',0,big(ends),lambda q:(*q[:-1],q[-1]*2)); edit('end-of-a-later-circuit',0,big(ends),lambda q:(31,4*p[0][3]+q[1]%4,q[2]))
if no: edit('not-row-left-out',0,big(no),lambda q:(*q[:-1],0)); edit('not-row-of-what-is-broken',0,big(no),lambda q:(q[0],p[q[0]][3]+1,q[2]))
edit('ghost-step',0,big(plus),lambda q:(30,q[1],q[2]))
j=max(range(144),key=lambda j:l[3][j]); edit('place-less',3,j,lambda w:w*9//10); edit('place-more',3,j,lambda w:w*11//10); edit('place-huge',3,j,lambda w:2**47 if w<2**47 else 0)
if l[1]: i=max(range(len(l[1])),key=lambda i:l[1][i][3]); edit('convexity',1,i,dn); edit('neighbour',1,i,lambda q:(q[0],q[1]-1 if q[1]>1 else q[1]+1,*q[2:])); edit('far-neighbour',1,i,lambda q:(q[0],31,31,q[3]))
if l[2]: edit('width',2,max(range(len(l[2])),key=lambda i:l[2][i][1]),lambda q:(q[0],q[1]*2))
s=max((l[0][i] for i in plus),key=lambda q:q[-1])[0]; x,n,h,k=p[s]
def path(name,q): r=list(p); r[s]=q; a=lean(p,l); old=a[:a.index(']')]; new=lean(r,l); put(name,new[:new.index(']')]+a[a.index(']'):])
path('angle',(x+1,n,h,k)); path('kind',(x,n,h,(k+1)%5))
if k!=5: path('mirror',(x,1-n,h,k))                               # the width is the same in the mirror, and at the half turn
if k not in(0,5): path('half-turn',(x,n,1-h,k))                   # so is the circuit 0, two parallel sides, at the half turn
R=''.join('/- %s -/ theorem t%d : check (%s) = %s := by decide +kernel\n'%(a,i,c,b) for i,(a,b,c) in enumerate(T))
H='module\nimport all Leaf\nimport all Const\nset_option maxRecDepth 100000\nnamespace Strip\nnoncomputable def check1 := check\n'
open(here+'/lean/Faults.lean','w').write(H+R+'theorem count : checkAll 2 [%s] = false := by decide +kernel\nend Strip\n'%asis)
r=subprocess.run([here+'/build.sh','Faults'],capture_output=True,text=True,env={**os.environ,'NEED':'1200','LIMIT':'100'}); print(r.stdout.strip()); ok='exit 0' in r.stdout and 'error' not in r.stdout
print('leaf %d: %d faults in the leaf and one in the count %s; accepted as it stands: %s'%(at,len(T)-1,'found false' if ok else 'NOT ALL FOUND FALSE',ok)); print(', '.join(a for a,_,_ in T[1:]))
# faults in the numbers of the shape, larger than the room in a leaf (up to 0.4%): the leaf has to become false
C=const(o); bad=0; z=(o.R+[o.W])[k][1];                    # the right side of the heaviest row
V={'sine':('def s16 : Nat := %d'%S(16),'def s16 : Nat := %d'%(S(16)+2**24)),'sum':('def bigM : Nat := %d'%M,'def bigM : Nat := %d'%(M*101//100)),'limit':('def bigP : Nat := %d'%P,'def bigP : Nat := %d'%(P*99//100)),
   'side':((str(z)+'⟩'),(str(z*9//10)+'⟩'))}
import tempfile,shutil
E=dict(os.environ); root=here+'/../../lean'; L=subprocess.run(['lake','env','which','lean'],cwd=root,capture_output=True,text=True).stdout.strip(); E['LEAN_PATH']='.'
for v,(a,b) in V.items():
    assert C.count(a)==1,v; d=tempfile.mkdtemp(); open(d+'/Const.lean','w').write(C.replace(a,b)); shutil.copy(here+'/lean/Leaf.lean',d); open(d+'/F.lean','w').write(H+'theorem f : check (%s) = false := by decide +kernel\nend Strip\n'%asis)
    c=[subprocess.run([L,*z],cwd=d,env=E,capture_output=True,text=True).returncode for z in(['-o','Const.olean','Const.lean'],['-o','Leaf.olean','Leaf.lean'],['F.lean'])]; print('%s: %s'%(v,'found false' if c==[0,0,0] else 'NOT %s'%c)); bad+=c!=[0,0,0]; shutil.rmtree(d)
sys.exit(bad>0 or not ok)

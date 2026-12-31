#!/usr/bin/env python3
"""gen.py HEAD TREE EVERY FROM FILES [ALSO ..]: writes lean/Const.lean, and lean/Data0.lean and so on: one leaf in EVERY from the number FROM on, and the leaves ALSO, over FILES files."""
import sys
from whole import *
def pack(l,bits):
    r=0
    for e in reversed(l): assert 0<=e<2**bits; r=r<<bits|e
    return r
tf=lambda b:'true' if b else 'false'
def lean(p,l):
    rw,sp,wd,reg=l; b=max(1,max(reg).bit_length()); assert len(p)<=31
    f=[len(rw),pack([j|s<<5|w<<10 for s,j,w in rw],54),len(sp),pack([y|a<<12|c<<17|w<<22 for y,a,c,w in sp],66),len(wd),pack([j|w<<7 for j,w in wd],51),b,pack(reg[::-1],b)]
    return '⟨[%s], %s⟩'%(', '.join('⟨%d, %s, %s, %d⟩'%(x,tf(n),tf(h),k) for x,n,h,k in p),', '.join('0x%x'%z if z>9999 else str(z) for z in f))
def const(o):
    d=lambda n,v:'def %s : Nat := %s\n'%(n,v); r=''
    for i,(t,z,_) in enumerate(o.R+[o.W]): t=t+[(0,0)]*(3-len(t)); r+='  | %s => ⟨%s, %d⟩\n'%(i if i<5 else '_',', '.join('%d, %d'%(a,q) for a,q in t),z)
    return ('module\n\n@[expose] public section\n/-! The whole numbers of the hexagon, written by `gen.py`. A sine is over 2^48, a length over 2^40. -/\nnamespace Strip\n'
        '/-- A relation: up to three angles with their factors, and the right side. -/\nstructure Rel where\n  (a p b q c r z : Nat)\n/-- The five circuits, and the width. -/\ndef rel : Nat → Rel\n'+r+d('one',SC)+d('s16',S(16))+d('s32',S(32))+d('bigP',P)+d('bigM',M)
        +'/-- The sines of 0 to 32 steps, 48 bits each. -/\n'+d('tab',pack([S(k) for k in range(33)],48))+d('full','Nat.pow 2 221184')+'/-- `P` at each place, and 2^95 at each angle. -/\n'+d('places','Nat.mul bigP (Nat.div (Nat.sub full 1) (Nat.sub (Nat.pow 2 1536) 1))')
        +d('tops','Nat.mul (Nat.pow 2 95) (Nat.div (Nat.sub full 1) (Nat.sub (Nat.pow 2 96) 1))')+'end Strip\n')
if __name__=='__main__':
    o=Shape(sys.argv[1]); every,start,files=map(int,sys.argv[3:6]); also=set(map(int,sys.argv[6:])); out=[]; total=0
    for i,(p,it) in enumerate(walk(o,sys.argv[2])):
        total+=1
        if i%every==start or i in also: l=convert(o,p,it); assert check(o,p,l)>0; out.append(lean(p,l))
    open('lean/Const.lean','w').write(const(o))
    for f in range(files):
        z=out[f::files]; open('lean/Data%d.lean'%f,'w').write('module\nimport all Leaf\nimport all Const\nnamespace Strip\nset_option maxRecDepth 100000\ntheorem ok%d : checkAll %d [\n%s\n] = true := by decide +kernel\n#print axioms ok%d\nend Strip\n'%(f,len(z),',\n'.join(z),f))
    print('%d leaves of %d in %d files, %d bytes a leaf'%(len(out),total,files,sum(len(x.encode())+2 for x in out)/len(out)))

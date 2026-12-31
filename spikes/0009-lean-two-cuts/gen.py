#!/usr/bin/env python3
"""gen.py TWO.GZ EVERY FROM FILES [ALSO ..]: writes lean/Const.lean, and lean/Data0.lean and so on: one leaf in EVERY from the number FROM on, and the leaves ALSO, over FILES files."""
import os, sys
from whole import *
def pack(l, bits):                                                         # the first entry lowest
    r = 0
    for e in reversed(l): assert 0 <= e < 2**bits; r = r << bits | e
    return r
def lean(p, R, l):
    where = [(i, j) for i, (x, s, k) in enumerate(p) for j in range(len(rows(k, x, s)))]; rw, sp, wd, reg = l; b = max(1, max(reg).bit_length())
    st = ', '.join('⟨%d, %s, %d⟩' % (x, 'true' if s < 0 else 'false', KINDS.index(k)) for x, s, k in p); assert len(p) <= 32
    f = [len(rw), pack([where[i][1] | where[i][0] << 3 | w << 8 for i, w in rw], 52), len(sp), pack([y | a << 12 | c << 17 | w << 22 for y, a, c, w in sp], 66), len(wd), pack([j | w << 7 for j, w in wd], 51), b, pack(reg[::-1], b)]
    return '⟨[%s], %s⟩' % (st, ', '.join(map(str, f)))
def const():
    d = lambda n, v: 'def %s : Nat := %s\n' % (n, v)
    return ('module\n\n@[expose] public section\n/-! The whole numbers of the shape, written by `gen.py` from `whole.py`. A sine is over 2^48, a length over 2^40. -/\nnamespace Cut.Leaf\n' + d('one', SC) + d('cA', A) + d('cB', B) + d('cC', C) + d('rW', W1*SC) + d('rH', W2*SC)
            + d('rV', (CHI - CLO)*SC) + d('T1', T1) + d('T2', T2) + d('s16', S[16]) + d('s32', S[32]) + d('bigP', P) + d('bigM', M) + '/-- The sines of 0 to 32 steps, 48 bits each. -/\n' + d('tab', pack(S[:33], 48))
            + d('full', 'Nat.pow 2 221184') + '/-- `P` at each place, and 2^95 at each angle. -/\n' + d('places', 'Nat.mul bigP (Nat.div (Nat.sub full 1) (Nat.sub (Nat.pow 2 1536) 1))')
            + d('tops', 'Nat.mul (Nat.pow 2 95) (Nat.div (Nat.sub full 1) (Nat.sub (Nat.pow 2 96) 1))') + 'end Cut.Leaf\n')
if __name__ == '__main__':
    name, every, start, files = sys.argv[1], *map(int, sys.argv[2:5]); also = set(map(int, sys.argv[5:])); out = []
    for i, (p, R, items) in enumerate(walk(name)):
        if i % every == start or i in also: l = convert(R, items); assert check(R, l) > 0; out.append(lean(p, R, l))
    if not os.path.exists('lean/Const.lean') or open('lean/Const.lean').read() != const(): open('lean/Const.lean', 'w').write(const())
    for f in range(files):
        o = out[f::files]; open('lean/Data%d.lean' % f, 'w').write('import Leaf\nnamespace Cut.Leaf\nset_option maxRecDepth 100000\ntheorem ok%d : checkAll %d [\n%s\n] = true := by decide +kernel\n#print axioms ok%d\nend Cut.Leaf\n' % (f, len(o), ',\n'.join(o), f))
    print('%d leaves in %d files, %d bytes a leaf' % (len(out), files, sum(len(o.encode()) + 2 for o in out)/len(out)))

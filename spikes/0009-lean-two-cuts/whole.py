#!/usr/bin/env python3
"""whole.py TWO.GZ [FAULT LEAF]: turns the proof file of TWO.md (sister repo) into leaves of whole numbers and checks each one with no floating point, every error counted against it.
The weights of the file are only a proposal. `check` decides, and `lean/Leaf.lean` does the same steps.

Units: a sine is over 2^48, known to within 1. A length is over 2^40. A place's coefficient may be at most P. Angles are in steps of 180/1152 degrees, taken mod 2304.
What is used of h: h(x) >= 0, h(x) <= 1/2, the sum over the 144 places is at most M / 2^40, the width at place 0 is the least of the 72, and convexity.
A row says: sum of coefficients times h >= right side. The errors of three sines cost at most 3/2, and that of a right side at most 1, so each row gives up 3 and each convexity 2 (in 1/2^48)."""
import gzip, math, sys
from decimal import Decimal as D, getcontext, ROUND_CEILING
getcontext().prec = 60
F, H, G, KT, KP = 16, 1152, 2304, 544, 320
PI = D('3.14159265358979323846264338327950288419716939937510582')
def sine(x):
    s = u = x; k = 1
    while abs(u) > D(10)**-50: u = -u*x*x/((k + 1)*(k + 2)); k += 2; s += u
    return s
SC, LC = 2**48, 2**40
S = [int((sine(PI*min(k, H - k)/H)*SC + D("0.5")) // 1) for k in range(H + 1)]
up = lambda x: int((x*LC).to_integral_value(ROUND_CEILING))
M = up(72/PI*(1 + D(10)**-9)); W1 = -(-M//72); W2 = up(D('.3680')); CLO = up(D('.025'))
CHI = (W1*(S[KT] + S[KT - KP] + S[KP]))//(2*S[KT]) + up(D('.0020'))          # the strip of the cuts: CLO <= n . p <= CHI
P = 2**18*SC                                                               # what a place's coefficient may be
BITS = 44
A, B, C = S[KT], S[KT - KP], S[KP]                                         # sin 85, sin 35, sin 50
T1, T2 = A*CHI, B*W1 + C*W2 - A*CLO                                        # right sides of the two cuts, over 2^88
KINDS = 'WHVDXY'
def rows(k, x, s):
    """What is known in the child k of the branch at the angle x with the sign s: (terms, sign, right side)."""
    t, p = x + s*KT, x + s*KP; w = ([(x, SC), (x + H, SC)], W1*SC); h = ([(t, SC), (t + H, SC)], W2*SC); v = ([(p, SC), (p + H, SC)], (CHI - CLO)*SC)
    e = [(p, A), (x + H, B), (t + H, C)]; f = [(p + H, A), (x, B), (t, C)]; no = lambda r: (*r, -1); yes = lambda r: (*r, 1)
    if k == 'W': return [yes(w)]
    if k == 'H': return [yes(h), no(w)]
    if k == 'V': return [yes(v), no(w), no(h)]
    if k == 'D': return [yes((e, T1)), yes((f, T1)), no(w), no(h), no(v)]
    g, i = (e, f) if k == 'X' else (f, e); return [yes((g, T2)), no((i, T1)), no(w), no(h), no(v)]
def check(R, leaf, full=False):
    """leaf = (row weights [(i, w)], convexity off the regular places [(y, y - a, b - y, w)], widths [(j, w)], convexity at the places [w] * 144). Returns the room, which has to be over 0."""
    rw, sp, wd, reg = leaf; c = {}; r = 0
    def add(y, z): c[y % G] = c.get(y % G, 0) + z
    for i, w in rw:
        t, z, s = R[i]; assert 0 <= w < 2**BITS; r += w*(s*z - 3*LC)
        for y, q in t: add(y, s*w*q)
    for y, a, b, w in sp:
        assert 0 <= w < 2**BITS and 0 < a and 0 < b and a + b <= 2*F; r -= 2*w*LC; add(y - a, w*S[b]); add(y + b, w*S[a]); add(y, -w*S[a + b])
    for j, w in wd: assert 0 <= w < 2**BITS and 0 < j < 72; add(j*F, w*SC); add(j*F + H, w*SC); add(0, -w*SC); add(H, -w*SC)
    assert len(reg) == 144
    for j, w in enumerate(reg): assert 0 <= w < 2**BITS; r -= 2*w*LC; add(j*F - F, w*S[F]); add(j*F + F, w*S[F]); add(j*F, -w*S[2*F])
    if full: return c
    for y, z in c.items():
        if z > (0 if y % F else P): return -1
    return r - P*M
def greatest(R, leaf): return max(z for y, z in check(R, leaf, True).items() if y % F == 0)
def convert(R, items, scale=1 - 4e-6):
    """Whole weights from those of the file. A coefficient off the places that rounding left over 0 is taken away by convexity there."""
    f = 2**18/(math.pi/72)*scale; n = 72; Y = sorted({*range(0, G, F), *(y % G for t, _, _ in R for y, _ in t)}); m = len(Y); rw = []; sp = {}; wd = []; reg = [0]*144
    nb = lambda i: (Y[i] - Y[i - 1] if i else G - Y[-1], Y[i + 1] - Y[i] if i < m - 1 else G - Y[i])
    for x in items:
        i, w = x.split(':'); i = int(i); w = int(w)*1e-8*f
        if i >= m + n - 1 and len(R[i - m - n + 1][0]) == 3: w *= SC/A                      # the rows of the cuts are sin 85 times those of the file
        w = round(w)
        if w == 0: continue
        if i < m:
            a, b = nb(i)
            if a == b == F and Y[i] % F == 0: reg[Y[i]//F] = w
            else: sp[Y[i]] = [a, b, w]
        elif i < m + n - 1: wd.append((i - m + 1, w))
        else: rw.append((i - m - n + 1, w))
    c = {}
    def conv(y, q):
        a, b, _ = sp.setdefault(y, [*nb(Y.index(y)), 0])
        for z, k in ((y - a, S[b]), (y + b, S[a]), (y, -S[a + b])): c[z % G] = c.get(z % G, 0) + q*k
    for i, w in rw:
        for y, q in R[i][0]: c[y % G] = c.get(y % G, 0) + R[i][2]*w*q
    for y, (a, b, w) in list(sp.items()): conv(y, w)
    for _ in range(100000):                                                             # one place after another, as taking away at one adds at the next
        bad = [y for y, z in c.items() if y % F and z > 0]
        if not bad: break
        for y in bad:
            if c[y] > 0: a, b = nb(Y.index(y)); q = -(-c[y]//S[a + b]); conv(y, q); sp[y][2] += q
    l = rw, [(y, *q) for y, q in sorted(sp.items())], wd, reg; q = greatest(R, l)
    return l if q <= P or scale < .99 else convert(R, items, scale*P/q*(1 - 1e-7))              # too much at a place: all weights a little smaller
def walk(name):
    """Yields each leaf of the tree with its path and its rows."""
    I = iter(gzip.open(name, 'rt').read().strip().split('\n')); assert next(I).split() == 'P 72 16 34 20 .3680 .0020 0.025'.split()
    for a in KINDS[1:]:
        for b in KINDS[1:]:
            st = [[(0, 1, a), (0, -1, b)]]
            while st:
                p = st.pop(); l = next(I).split()
                if l[0] == 'B': x, s = int(l[1]), int(l[2]); assert 0 <= x < G and s in (1, -1); st += [p + [(x, s, k)] for k in KINDS[::-1]]
                else: assert l[0] == 'L'; yield p, [r for x, s, k in p for r in rows(k, x, s)], l[1:]
    assert next(I, None) is None
def area():
    s = lambda k: sine(PI*k/H); w1, w2, lo, hi = (D(x)/LC for x in (W1, W2, CLO, CHI)); a, b, c = s(KT), s(KT - KP), s(KP); d1 = (b*w1 + c*w2)/a - hi
    assert 0 < lo <= d1 and T1 <= T2; return w1*w2/a - (d1*d1 + lo*lo)*a/(2*b*c)
FAULTS = {'sine': lambda R, l: S.__setitem__(F, S[F] + 2**20), 'row-weight': lambda R, l: l[0].__setitem__(0, (l[0][0][0], l[0][0][1]*99//100)), 'row-left-out': lambda R, l: l[0].pop(0),
          'side': lambda R, l: R.__setitem__(l[0][0][0], (R[l[0][0][0]][0], R[l[0][0][0]][1]*999//1000, R[l[0][0][0]][2])), 'convexity': lambda R, l: l[3].__setitem__(max(range(144), key=lambda j: l[3][j]), 0),
          'sum': lambda R, l: globals().__setitem__('M', M*1001//1000)}
if __name__ == '__main__':
    name = sys.argv[1]; fault = sys.argv[2] if len(sys.argv) > 2 else None; at = int(sys.argv[3]) if fault else -1; n = bad = 0; least = (9, 0); top = 0; size = 0
    for p, R, items in walk(name):
        l = convert(R, items)
        if fault and n < at: n += 1; continue
        if fault: assert check(R, l) > 0; FAULTS[fault](R, l)
        z = check(R, l); n += 1; bad += z <= 0; least = min(least, (z/(P*M), n - 1)); top = max(top, *(q[-1] for part in l[:3] for q in part), *l[3])
        if fault: print(fault, 'refused' if z <= 0 else 'NOT REFUSED'); sys.exit(z > 0)
    assert n == 6750, n
    print('%s: %d leaves, %d refused, least room %.3e in leaf %d, greatest weight 2^%.1f, area %.10f' % ('REFUSED' if bad else 'ACCEPTED', n, bad, *least, math.log2(top), area())); sys.exit(bad > 0)

"""gen.py [every] [first]: writes Data.lean, with one leaf in `every` of the tree at 0.985, and Sample.lean, which has the kernel check them. Each is first tested here."""
import struct, sys
from itertools import combinations
from functools import cmp_to_key
every = int(sys.argv[1]) if len(sys.argv) > 1 else 985; first = int(sys.argv[2]) if len(sys.argv) > 2 else 0
D = '../../0005-cover-loop/certificates/five-9850/'; N = 4096; B = 2**100
L = open(D + 'shape.txt').read().split('\n'); goal = int(L[0]); E = [tuple(map(int, l.split())) for l in L[1:] if l]; assert goal == 9850 and len(E) == 5
x = lambda a, b: a[0]*b[1] - a[1]*b[0]; R = []
for i, j, k in combinations(range(5), 3):
    m = (x(E[j], E[k]), x(E[k], E[i]), x(E[i], E[j]))
    if min(m) > 0 or max(m) < 0: R.append(((i, j, k), tuple(map(abs, m))))
assert [r for r, _ in R] == [(0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4)]
V = [[(m*E[j][0], m*E[j][1]) for j, m in zip(r, mu)] for r, mu in R]; C = [sum(m*E[j][2] for j, m in zip(r, mu)) for r, mu in R]
def turned(v, f, q, a):
    c, s = N*N - a*a, 2*a*N
    for _ in range(q): c, s = -s, c
    y = c*v[1] - s*v[0]; return (c*v[0] + s*v[1], -y if f else y)
half = lambda v: 0 if v[1] > 0 or (v[1] == 0 and v[0] > 0) else 1
def leaf(path, w, z):
    path, w = zip(*((p, k) for p, k in zip(path, w) if k))     # steps of weight 0 are left out
    vs = [(k*p, k*q) for (f, u, a, r), k in zip(path, w) for n in V[r] for p, q in [turned(n, f, u, a)]]; total = sum(k*(N*N + a*a)*C[r] for (_, _, a, r), k in zip(path, w))
    o = sorted(range(len(vs)), key=cmp_to_key(lambda i, j: half(vs[i]) - half(vs[j]) or -x(vs[i], vs[j]))); p = [0, 0]; pts = []
    for i in o: p = [p[0] + vs[i][0], p[1] + vs[i][1]]; pts.append(p)
    assert p == [0, 0]; m = max(abs(t) for q in pts for t in q); s = max(m.bit_length() - 40, 0); z = [t << s + 10 for t in z]; rad = total*10000//(goal*2**20)
    assert all((a - z[0])**2 + (b - z[1])**2 <= rad*rad for a, b in pts), 'falls short'
    return '⟨[%s], %s, %d, %d, %d⟩' % (', '.join('⟨%s, %d, %d, %d, %d⟩' % ('true' if f else 'false', u, a + N, r, k) for (f, u, a, r), k in zip(path, w)), o, z[0] + B, z[1] + B, rad)
out = []; count = 0
def read(b, path):
    i = 0; parts = []
    def go(path):
        global count
        nonlocal i
        t = b[i]; i += 1
        if t == 0:
            w = struct.unpack_from('<%dH' % len(path), b, i); i += 2*len(path); z = struct.unpack_from('<2i', b, i); i += 8
            if count % every == first: out.append(leaf(path, w, z))
            count += 1
        elif t == 1:
            f, a = struct.unpack_from('<Bh', b, i); i += 3
            for r in range(4): go(path + [(f >> 2, f & 3, a, r)])
        else: parts.append((struct.unpack_from('<I', b, i)[0], path)); i += 4
    go(path); assert i == len(b); return parts
for k, p in read(open(D + 'top', 'rb').read(), []): assert not read(open(D + 'part-%d' % k, 'rb').read(), p)
assert count == 59092 and len(out) == len(range(first, count, every))
open('Data.lean', 'w').write('module\npublic import Leaf\n\n@[expose] public section\nopen Cover.Leaf\nset_option maxRecDepth 100000\ndef sample : List Leaf := [\n%s]\n' % ',\n'.join(out))
open('Sample.lean', 'w').write('module\npublic import Data\n\n@[expose] public section\nopen Cover.Leaf\nset_option profiler true\nset_option maxRecDepth 100000\ntheorem ok : checkAll %d sample = true := by decide +kernel\n#print axioms ok\n' % len(out))
print(len(out), 'leaves of', count, 'written,', sum(map(len, out)), 'bytes')

"""certificate_cover.py [files, 20 unless given]: writes SmallCover/Certificate/ and SmallCover/Certificate.lean from the tree at 0.985 of spikes/0005-cover-loop.

Nothing here is trusted: Lean's kernel checks what is written. Each leaf is tested here first, so that a fault shows early. A file is written only if its text changes."""
import struct, sys, os
from itertools import combinations
from functools import cmp_to_key
D = '../spikes/0005-cover-loop/certificates/five-9850/'; N = 4096; B = 2**127; FILES = int(sys.argv[1]) if len(sys.argv) > 1 else 20
L = open(D + 'shape.txt').read().split('\n'); goal = int(L[0]); E = [tuple(map(int, l.split())) for l in L[1:] if l]; assert goal == 9850 and len(E) == 5
x = lambda a, b: a[0]*b[1] - a[1]*b[0]; R = [(r, (x(E[r[1]], E[r[2]]), x(E[r[2]], E[r[0]]), x(E[r[0]], E[r[1]]))) for r in combinations(range(5), 3)]; R = [(r, m) for r, m in R if min(m) > 0]
assert [r for r, _ in R] == [(0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 4)]
V = [[(m*E[j][0], m*E[j][1]) for j, m in zip(r, mu)] for r, mu in R]; C = [sum(m*E[j][2] for j, m in zip(r, mu)) for r, mu in R]
def turned(v, f, q, a):
    c, s = N*N - a*a, 2*a*N
    for _ in range(q): c, s = -s, c
    y = c*v[1] - s*v[0]; return (c*v[0] + s*v[1], -y if f else y)
half = lambda v: 0 if v[1] > 0 or (v[1] == 0 and v[0] > 0) else 1
def leaf(path, w, z):
    k = [(p, u) for p, u in zip(path, w) if u][::-1]; vs = [(u*g, u*h) for (f, q, a, r), u in k for n in V[r] for g, h in [turned(n, f, q, a)]]; F = sum(u*(N*N + a*a)*C[r] for (_, _, a, r), u in k)
    o = sorted(range(len(vs)), key=cmp_to_key(lambda i, j: half(vs[i]) - half(vs[j]) or -x(vs[i], vs[j]))); p = [0, 0]; pts = []; assert len(o) < 64
    for i in o: p = [p[0] + vs[i][0], p[1] + vs[i][1]]; pts.append(p)
    m = max(abs(t) for q in pts for t in q); s = max(m.bit_length() - 40, 0); z = [t << s + 10 for t in z]; rad = F*10000//(goal*2**20)
    assert p == [0, 0] and all((g - z[0])**2 + (h - z[1])**2 <= rad*rad for g, h in pts), 'falls short'
    return '.leaf %d %d %d %d' % (sum(u << 16*i for i, u in enumerate(w[::-1])), sum(i << 6*n for n, i in enumerate(o)), B - z[0], B - z[1])
count = [0, 0]; step = lambda f, a: '%s %d %d' % ('true' if f >> 2 else 'false', f & 3, a + N)
def read(b, part):
    i = 0
    def go(path):
        nonlocal i
        t = b[i]; i += 1
        if t == 0:
            w = struct.unpack_from('<%dH' % len(path), b, i); i += 2*len(path); z = struct.unpack_from('<2i', b, i); i += 8; count[0] += 1; return ('leaf', leaf(path, w, z), path)
        if t == 1:
            f, a = struct.unpack_from('<Bh', b, i); i += 3; count[1] += 1; return ('turn', step(f, a), [go(path + [(f >> 2, f & 3, a, r)]) for r in range(4)])
        k, = struct.unpack_from('<I', b, i); i += 4; return ('part', part(k), path)
    def run(path): r = go(path); assert i == len(b); return r
    return run
load = lambda n: open(D + n, 'rb').read(); names = []
def show(t): return '(%s)' % t[1] if t[0] == 'leaf' else '(.turn %s\n %s)' % (t[1], '\n '.join(map(show, t[2])))
steps = lambda path: '[%s]' % ', '.join('⟨%s, %d⟩' % (step(f << 2 | q, a).replace(' ', ', '), r) for f, q, a, r in path[::-1])
def put(name, text):
    if not os.path.exists(name) or open(name).read() != text: open(name + '.new', 'w').write(text); os.replace(name + '.new', name)
top = read(load('top'), lambda k: names.append(k) or k)([]); parts = []
def join(t):
    if t[0] == 'part': parts.append((t[1], t[2], show(read(load('part-%d' % t[1]), None)(t[2])))); return 'part%d' % t[1]
    if t[0] == 'leaf': parts.append(('Top%d' % len(parts), t[2], show(t))); return 'part%s' % parts[-1][0]
    return '(good_turn %s (by decide)\n %s)' % (t[1], '\n '.join(map(join, t[2])))
root = join(top); assert count == [59092, 19697] and len(set(names)) == len(names)
os.makedirs('SmallCover/Certificate', exist_ok=True); size = sum(len(p[2]) for p in parts); files = [[]]; at = 0
for p in parts:
    if at > size*len(files)/FILES: files.append([])
    files[-1].append(p); at += len(p[2])
head = 'module\n\npublic import SmallCover.Sound\n\n@[expose] public section\n\n/-! Written by `certificate_cover.py`. -/\n\nnamespace SmallCover\n\nset_option maxRecDepth 100000\n\n'
for i, f in enumerate(files):
    text = head + '\n'.join('theorem part%s : Good %s := good_of_check\n %s (by decide +kernel)\n' % (k, steps(p), t) for k, p, t in f) + '\nend SmallCover\n'; assert text.count('\n') <= 10000; put('SmallCover/Certificate/Part%d.lean' % i, text)
text = 'module\n\n' + ''.join('public import SmallCover.Certificate.Part%d\n' % i for i in range(len(files))) + head.split('public import SmallCover.Sound\n')[1] + '/-- The empty path is good. -/\ntheorem root_good : Good [] :=\n %s\n\nend SmallCover\n' % root
put('SmallCover/Certificate.lean', text); print(count[0], 'leaves,', count[1], 'branches,', len(parts), 'parts in', len(files), 'files,', size, 'bytes, longest part', max(p[2].count('.leaf') for p in parts), 'leaves; top', text.count('\n'), 'lines')

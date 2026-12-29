"""certificate.py <certificate>: writes ConvexCover/Certificate/ from the output of the search in spikes/0004-lean/search.

Not trusted: Lean checks what this writes. A part is a subtree of at most PER closed boxes, and a theorem: the kernel keeps all that it works out until
a theorem is done, at about 10 MB a box. A file holds parts of about FILE closed boxes. Certificate.lean joins the parts.
"""
import os, sys, glob
N = 1 << 20
PER, FILE = 40, 250
lines = open(sys.argv[1]).read().split('\n')
a, u1, u2 = map(int, lines[0].split())
assert a == 90544

def items(v):
    """The numbers of the check for a list, with the inner points of each run along the disc left out."""
    v = [x if x < 96 else 96 + x - 100 if x < 200 else 98 + x - 200 for x in v]
    n = len(v)
    return [x for i, x in enumerate(v) if not (x < 96 and v[i - 1] == (x - 1) % 96 and v[(i + 1) % n] == (x + 1) % 96)]

nodes = []  # (variable, left, right, closed boxes) or (None, lists, None, 1), built from the end of the file
stack = []
for l in reversed(lines[1:]):
    if not l:
        continue
    w = l.split()
    if w[0] == 's':
        left, right = stack.pop(), stack.pop()
        nodes.append((int(w[1]), left, right, nodes[left][3] + nodes[right][3]))
    else:
        v = list(map(int, w[2:]))
        lists = []
        for _ in range(int(w[1])):
            k, n = v[:2]
            lists.append((k, items(v[2:2 + n])))
            v = v[2 + n:]
        assert not v
        nodes.append((None, lists, None, 1))
    stack.append(len(nodes) - 1)
top, = stack

def halves(b, j):
    c, h = b
    assert h[j] % 2 == 0
    g, p, q = h[:], c[:], c[:]
    g[j] //= 2
    p[j] -= g[j]
    q[j] += g[j]
    return (p, g), (q, g)

box = lambda b: '⟨' + ', '.join(str(x) for x in b[0] + b[1]) + '⟩'
def tree(i, d):
    j, l, r, _ = nodes[i]
    if j is None:
        return ' ' * min(d, 40) + '(.shut [' + ', '.join(f'({k}, {q})' for k, q in l) + '])'
    return ' ' * min(d, 40) + f'(.cut {j}\n{tree(l, d + 1)}\n{tree(r, d + 1)})'

parts = []
def join(i, b, d):
    j, l, r, n = nodes[i]
    pad = '  ' + ' ' * d
    if n <= PER:
        parts.append((i, b))
        return f'{pad}(check_covered _ part{len(parts) - 1})'
    p, q = halves(b, j)
    return (f'{pad}(covered_of_halve (i := {j}) (b := {box(b)}) (b₁ := {box(p)})\n{pad} (b₂ := {box(q)}) (by decide +kernel)\n'
            f'{join(l, p, d + 1)}\n{join(r, q, d + 1)})')

os.makedirs('ConvexCover/Certificate', exist_ok=True)
for f in glob.glob('ConvexCover/Certificate/Part*.lean'):
    os.remove(f)
proof = join(top, ([u1 // 2, u1 // 2, 0, 0, 0], [u1 // 2, u1 // 2, u2, u2, N]), 0)
files, count = [[]], 0
for k, (i, b) in enumerate(parts):
    if count + nodes[i][3] > FILE:
        files.append([])
        count = 0
    files[-1].append((k, i, b))
    count += nodes[i][3]
for f, ps in enumerate(files):
    s = f'''module

public import ConvexCover.Check

@[expose] public section

/-! Written by `certificate.py`: parts {ps[0][0]} to {ps[-1][0]} of the certificate, {sum(nodes[i][3] for _, i, _ in ps)} closed boxes. -/

namespace ConvexCover

set_option maxRecDepth 100000
'''
    for k, i, b in ps:
        s += f'''
def tree{k} : Tree :=
{tree(i, 1)}

theorem part{k} : check tree{k} {box(b)} = true := by decide +kernel
'''
    s += '\nend ConvexCover\n'
    assert s.count('\n') < 10000
    open(f'ConvexCover/Certificate/Part{f}.lean', 'w').write(s)
nl = '\n'
open('ConvexCover/Certificate.lean', 'w').write(f'''module

public import ConvexCover.Main
{nl.join(f'public import ConvexCover.Certificate.Part{k}' for k in range(len(files)))}

@[expose] public section

/-! Written by `certificate.py`: the parts of the certificate, joined into the starting box. -/

namespace ConvexCover

set_option maxRecDepth 100000 in
theorem root_covered : Covered root :=
{proof}

end ConvexCover
''')
print(len(parts), 'parts in', len(files), 'files;', nodes[top][3], 'closed boxes; largest part', max(nodes[i][3] for i, _ in parts))

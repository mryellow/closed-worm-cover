"""certificate_five_circuits.py TREE.XZ [files, 144 unless given]: writes FiveCircuits/Certificate/ and FiveCircuits/Certificate.lean from the tree of spikes/0010-lean-strip for heads/107.txt.

Nothing here is trusted: Lean's kernel checks what is written. Each leaf is tested here first, so that a fault shows early. A file is written only if its text changes."""
import hashlib, lzma, os, sys, tempfile
from multiprocessing import Pool
sys.path.insert(0, '../spikes/0010-lean-strip')
from whole import Shape, walk, convert, check
SHAPE = Shape('../spikes/0010-lean-strip/heads/107.txt'); MOST = 40; LEAVES = 23858                                  # MOST: leaves in a part
rel = lambda k: 0 if k == 5 else k + 1                                          # there 0 to 4 are the circuits and 5 the width; here 0 is W and 1 to 5 the circuits
def pack(l, bits):                                                              # the first entry lowest
    r = 0
    for e in reversed(l): assert 0 <= e < 2**bits; r = r << bits | e
    return r
def leaf(a):
    p, items = a; l = convert(SHAPE, p, items); assert check(SHAPE, p, l) > 0, 'falls short'; rw, sp, wd, reg = l; assert len(p) <= 31; b = max(1, max(reg).bit_length())
    at = lambda s, j: (4*rel(j // 4) + j % 4) | 31 << 5 if s == 31 else (0 if j == 0 else rel(j - 1) + 1) | len(p) - 1 - s << 5            # a path begins with its last step
    return '(.leaf %d %d %d %d %d %d %d %d)' % (len(rw), pack([at(s, j) | w << 10 for s, j, w in rw], 54), len(sp), pack([y | c << 12 | d << 17 | w << 22 for y, c, d, w in sp], 66), len(wd), pack([j | w << 7 for j, w in wd], 51), b, pack(reg[::-1], b))
turn = lambda x, n: '%d %s' % (x, 'true' if n else 'false')
def put(name, text):
    assert text.count('\n') <= 10000
    if not os.path.exists(name) or open(name).read() != text: open(name + '.new', 'w').write(text); os.replace(name + '.new', name)
class Node:                                                                     # a leaf has text, a branch has at and kids. A child with neither is ruled out, and Lean checks that it is
    def __init__(s): s.text = s.at = None; s.kids = {}; s.n = 0
def show(t): return '.out' if not t.n else t.text if t.text else '(.turn %s\n %s)' % (turn(*t.at), '\n '.join(show(t.kids.get(k) or Node()) for k in range(6)))
if __name__ == '__main__':
    raw = lzma.open(sys.argv[1]).read(); FILES = int(sys.argv[2]) if len(sys.argv) > 2 else 144
    assert hashlib.sha256(raw).hexdigest() == '3416afcc6be45e1b405dbf8723c36b34a0d3042216c47e8135894f006c0077a8', 'another tree'
    with tempfile.NamedTemporaryFile() as f: f.write(raw); f.flush(); L = list(walk(SHAPE, f.name))
    assert len(L) == LEAVES, len(L)
    with Pool(int(os.environ.get('JOBS', 4))) as pool: T = pool.map(leaf, L, 40)
    root = Node()
    for (p, _), text in zip(L, T):
        t = root; t.n += 1
        for x, n, half, k in p: at = (x + 1152*half, n); assert t.at in (None, at) and t.text is None; t.at = at; t = t.kids.setdefault(rel(k), Node()); t.n += 1
        assert t.at is None and t.text is None; t.text = text
    assert root.at == (0, 0) and sorted(root.kids) == [1, 2, 3, 4, 5]; parts = []; outs = [0]
    def join(t, m, path):
        if not t.n: outs[0] += 1; return '(close_out rfl)'
        if t.n <= MOST: parts.append((m, path, show(t), t.n)); return 'part%d' % (len(parts) - 1)
        return '(close_turn %s\n %s)' % (turn(*t.at), '\n '.join(join(t.kids.get(k) or Node(), m, [(*t.at, k)] + path) for k in range(6)))
    top = [join(root.kids[m], m, [(0, 0, m)]) for m in range(1, 6)]; assert sum(p[3] for p in parts) == LEAVES
    steps = lambda path: '[%s]' % ', '.join('⟨%s, %d⟩' % (turn(x, n).replace(' ', ', '), k) for x, n, k in path)
    os.makedirs('FiveCircuits/Certificate', exist_ok=True); size = sum(len(p[2]) for p in parts); files = [[]]; done = 0
    for i, p in enumerate(parts):
        if done > size*len(files)/FILES: files.append([])
        files[-1].append((i, *p)); done += len(p[2])
    head = 'module\n\npublic import FiveCircuits.Sound\n\n@[expose] public section\n\n/-! Written by `certificate_five_circuits.py`. -/\n\nnamespace FiveCircuits\n\nset_option maxRecDepth 100000\n\n'
    for f, l in enumerate(files):
        put('FiveCircuits/Certificate/Part%d.lean' % f, head + '\n'.join('theorem part%d : Closed %d %s := closed_of_check\n %s (by decide +kernel)\n' % (i, m, steps(p), t) for i, m, p, t, _ in l) + '\nend FiveCircuits\n')
    put('FiveCircuits/Certificate.lean', 'module\n\n' + ''.join('public import FiveCircuits.Certificate.Part%d\n' % f for f in range(len(files))) + head.split('public import FiveCircuits.Sound\n')[1]
        + ''.join('theorem start%d : Closed %d [⟨0, false, %d⟩] :=\n %s\n\n' % (m, m, m, t) for m, t in enumerate(top, 1))
        + '/-- The five paths of the start are closed. -/\ntheorem root_closed : ∀ m, 1 ≤ m → m < 6 → Closed m [⟨0, false, m⟩]\n' + ''.join('  | %d, _, _ => start%d\n' % (m, m) for m in range(1, 6)) + '\nend FiveCircuits\n')
    print(len(T), 'leaves in', len(parts), 'parts in', len(files), 'files,', outs[0], 'children ruled out above the parts,', size, 'bytes, longest file', max(sum(len(p[3]) for p in l) for l in files))

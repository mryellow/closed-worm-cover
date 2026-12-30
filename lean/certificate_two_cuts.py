"""certificate_two_cuts.py TWO.GZ [files, 48 unless given]: writes TwoCuts/Certificate/ and TwoCuts/Certificate.lean from the proof file of TWO.md of closed-worm-criterion.

Nothing here is trusted: Lean's kernel checks what is written. Each leaf is tested here first, so that a fault shows early. A file is written only if its text changes."""
import hashlib, os, sys
from multiprocessing import Pool
sys.path.insert(0, '../spikes/0009-lean-two-cuts')
from whole import walk, rows, convert, check, KINDS
MOST = 40                                                                       # leaves in a part
def pack(l, bits):                                                              # the first entry lowest
    r = 0
    for e in reversed(l): assert 0 <= e < 2**bits; r = r << bits | e
    return r
def leaf(a):
    p, R, items = a; l = convert(R, items); assert check(R, l) > 0, 'falls short'; rw, sp, wd, reg = l; assert len(p) <= 32
    at = [(len(p) - 1 - i, j) for i, (x, s, k) in enumerate(p) for j in range(len(rows(k, x, s)))]; b = max(1, max(reg).bit_length())      # a path begins with its last step
    return '(.leaf %d %d %d %d %d %d %d %d)' % (len(rw), pack([at[i][1] | at[i][0] << 3 | w << 8 for i, w in rw], 52), len(sp), pack([y | c << 12 | d << 17 | w << 22 for y, c, d, w in sp], 66), len(wd), pack([j | w << 7 for j, w in wd], 51), b, pack(reg[::-1], b))
turn = lambda x, s: '%d %s' % (x, 'true' if s < 0 else 'false')
def put(name, text):
    assert text.count('\n') <= 10000
    if not os.path.exists(name) or open(name).read() != text: open(name + '.new', 'w').write(text); os.replace(name + '.new', name)
class Node:                                                                     # a leaf has text, a branch has at and kids
    def __init__(s): s.text = s.at = None; s.kids = {}; s.n = 0
def show(t): return t.text if t.text else '(.turn %s\n %s)' % (turn(*t.at), '\n '.join(show(t.kids[k]) for k in KINDS))
if __name__ == '__main__':
    name = sys.argv[1]; FILES = int(sys.argv[2]) if len(sys.argv) > 2 else 48
    assert hashlib.sha256(open(name, 'rb').read()).hexdigest().startswith('7aa2e599'), 'another file'
    L = list(walk(name)); assert len(L) == 6750, len(L)
    with Pool(int(os.environ.get('JOBS', 4))) as pool: T = pool.map(leaf, L, 40)
    root = Node()
    for (p, _, _), text in zip(L, T):
        t = root; t.n += 1
        for x, s, k in p: assert t.at in (None, (x, s)) and t.text is None; t.at = (x, s); t = t.kids.setdefault(k, Node()); t.n += 1
        assert t.at is None and t.text is None; t.text = text
    parts = []; first = [0]
    def join(t, path):
        if not t.n: assert path[0] == (0, path[0][1], 'W') and t.at is None and t.text is None; first[0] += 1; return '(close_start %s _)' % ('true' if path[0][1] < 0 else 'false')      # W fails at the start
        if t.n <= MOST and len(path) > 1: parts.append((path, show(t), t.n)); return 'part%d' % (len(parts) - 1)
        return '(close_turn %s\n %s)' % (turn(*t.at), '\n '.join(join(t.kids.get(k) or Node(), [(*t.at, k)] + path) for k in KINDS))
    top = join(root, []); assert first[0] == 6 and sum(n for _, _, n in parts) == 6750
    steps = lambda path: '[%s]' % ', '.join('⟨%s, %d⟩' % (turn(x, s).replace(' ', ', '), KINDS.index(k)) for x, s, k in path)
    os.makedirs('TwoCuts/Certificate', exist_ok=True); size = sum(len(p[1]) for p in parts); files = [[]]; done = 0
    for i, p in enumerate(parts):
        if done > size*len(files)/FILES: files.append([])
        files[-1].append((i, *p)); done += len(p[1])
    head = 'module\n\npublic import TwoCuts.Sound\n\n@[expose] public section\n\n/-! Written by `certificate_two_cuts.py`. -/\n\nnamespace TwoCuts\n\nset_option maxRecDepth 100000\n\n'
    for f, l in enumerate(files):
        put('TwoCuts/Certificate/Part%d.lean' % f, head + '\n'.join('theorem part%d : Closed %s := closed_of_check\n %s (by decide +kernel)\n' % (i, steps(p), t) for i, p, t, _ in l) + '\nend TwoCuts\n')
    put('TwoCuts/Certificate.lean', 'module\n\n' + ''.join('public import TwoCuts.Certificate.Part%d\n' % f for f in range(len(files))) + head.split('public import TwoCuts.Sound\n')[1] + '/-- The empty path is closed. -/\ntheorem root_closed : Closed [] :=\n %s\n\nend TwoCuts\n' % top)
    print(len(T), 'leaves in', len(parts), 'parts in', len(files), 'files,', size, 'bytes, longest file', max(sum(len(p[2]) for p in l) for l in files))

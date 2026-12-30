"""second.py <dir> [every] [processes]: a second reader of the same trees, written with exact fractions and its own reasoning steps.

It differs from the Rust checker where it can: real turns as fractions (not scaled), P built by support function values instead of partial sums,
the relations from solving for the shift, and the radius compared as squares with no dropped bits. `every` checks one leaf in that many, but
always reads the whole tree and counts it.

The same command goes on where a killed run stopped. What was tested is in <dir>.second-<every>, by the hash of each part's bytes, and holds only for
this very file, shape and top. A line is written at the end of each part and every 30 seconds inside one (SAVE=secs)."""
import struct, sys, os, json, time, hashlib, multiprocessing as mp
from fractions import Fraction as F
from itertools import combinations
def rels(n, c):
    out = []; m = len(n); x = lambda a, b: a[0]*b[1] - a[1]*b[0]
    for i, j in combinations(range(m), 2):
        if x(n[i], n[j]) == 0 and n[i][0]*n[j][0] + n[i][1]*n[j][1] < 0:
            q = F(-(n[i][0] or n[i][1]), (n[j][0] if n[i][0] else n[j][1])); out.append(((i, j), (F(1), q)))
        for k in range(j+1, m):
            d = x(n[j], n[k])            # n_i + a n_j + b n_k = 0
            if d == 0: continue
            a, b = F(-x(n[i], n[k]), d), F(-x(n[j], n[i]), d)
            if a > 0 and b > 0: out.append(((i, j, k), (F(1), a, b)))
    for e, mu in out: assert all(sum(u*n[j][t] for j, u in zip(e, mu)) == 0 for t in (0, 1))
    return [(e, mu, sum(u*c[j] for j, u in zip(e, mu))) for e, mu in out]
def main():
    d = sys.argv[1]; every = int(sys.argv[2]) if len(sys.argv) > 2 else 1; procs = int(sys.argv[3]) if len(sys.argv) > 3 else 1; assert every > 0 and procs > 0
    L = open(os.path.join(d, 'shape.txt')).read().split('\n'); goal = F(int(L[0]), 10000); E = [tuple(map(int, l.split())) for l in L[1:] if l]
    n = [(a, b) for a, b, _ in E]; c = [F(z, 2**20) for *_, z in E]; R = rels(n, c); worst = [F(10)]
    # the Rust weights are for relations scaled to whole numbers and turns scaled by N^2 + a^2
    scale = []
    for e, mu, _ in R:
        x = lambda a, b: a[0]*b[1] - a[1]*b[0]
        w = abs(x(n[e[1]], n[e[2]])) if len(e) == 3 else abs(n[e[1]][0] if n[e[0]][0] else n[e[1]][1]); scale.append(w)
    def turned(v, flip, q, t):
        co, si = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        for _ in range(q): co, si = -si, co
        y = (co*v[0] + si*v[1], co*v[1] - si*v[0]); return (y[0], -y[1]) if flip else y
    def leaf(path, w, z):
        edges, total = [], F(0)
        for (flip, q, a, r), k in zip(path, w):
            if k == 0: continue
            e, mu, s = R[r]; k = k*scale[r]*(4096*4096 + a*a); total += k*s
            for j, u in zip(e, mu): v = turned(n[j], flip, q, F(a, 4096)); edges.append((k*u*v[0], k*u*v[1]))
        up = sorted((v for v in edges if v[1] > 0 or (v[1] == 0 and v[0] > 0)), key=lambda v: -F(v[0], v[1]) if v[1] else F(-10**30))
        dn = sorted((v for v in edges if not (v[1] > 0 or (v[1] == 0 and v[0] > 0))), key=lambda v: -F(v[0], v[1]) if v[1] else F(-10**30))
        p = [F(0), F(0)]; pts = []
        for v in up + dn: p[0] += v[0]; p[1] += v[1]; pts.append(tuple(p))
        assert p == [0, 0]
        m = max(abs(int(x)) for q in pts for x in q); s = max(m.bit_length() - 40, 0); best = None
        # any centre will do: the file's, in its units
        r2 = max((x - z[0]*2**(s+10))**2 + (y - z[1]*2**(s+10))**2 for x, y in pts)
        assert total > 0 and total**2 >= goal**2 * r2, ('leaf falls short', float(total), float(r2)**.5); worst[0] = min(worst[0], F(int(total**2 / r2 * 10**12), 10**12))
    load = lambda name: open(os.path.join(d, name), 'rb').read(); sha = lambda b: hashlib.sha256(b).hexdigest()
    def read(b, path, named, start=0, tick=None):   # leaves before `start` were tested by an earlier run: read and counted only
        i = 0; seen = [0, 0, 0, 0]       # leaves, branches, leaves tested, branches with a flip
        def go(path):                    # recursion here, none in the Rust reader
            nonlocal i
            t = b[i]; i += 1
            if t == 0:
                w = struct.unpack_from('<%dH' % len(path), b, i); i += 2*len(path); z = struct.unpack_from('<2i', b, i); i += 8
                if seen[0] % every == 0:
                    if seen[0] >= start: leaf(path, w, z)
                    seen[2] += 1
                seen[0] += 1
                if tick and seen[0] > start: tick(seen[0])
            elif t == 1:
                f, a = struct.unpack_from('<Bh', b, i); i += 3; assert f < 8 and abs(a) <= 4096; seen[1] += 1; seen[3] += f >> 2
                for r in range(len(R)): go(path + [(bool(f & 4), f & 3, a, r)])
            elif t == 2: k, = struct.unpack_from('<I', b, i); i += 4; assert named is not None, 'a part names another part'; named.append((k, path))
            else: raise ValueError(t)
        go(path); assert i == len(b), 'bytes left over'; return seen
    top = load('top'); parts = []; total = read(top, [], parts); assert len({k for k, _ in parts}) == len(parts)
    key = sha(json.dumps([sha(open(__file__, 'rb').read()), sha(load('shape.txt')), sha(top), every]).encode()); log = d.rstrip('/') + '.second-%d' % every; done, begun = {}, {}
    if os.path.exists(log):
        rows = open(log).read().split('\n')
        if rows[0] == key:
            for x in rows[1:]:
                try: q = json.loads(x); (done if 'seen' in q else begun)[q['part']] = q
                except ValueError: pass  # a line cut short by a crash; that work is done again
        else: os.replace(log, log + '.old'); print('the file, shape, top or checker changed: starts anew, the old progress is in', log + '.old', flush=True)
    for k, _ in parts:                   # a part that changed since its test is tested again
        if k in done and sha(load('part-%d' % k)) != done[k]['sha']: del done[k]; print('part %d changed since its test: it is tested again' % k, flush=True)
    keep = lambda rows, f: (f.write(''.join(x + '\n' for x in rows)), f.flush(), os.fsync(f.fileno()))
    with open(log + '.new', 'w') as f: keep([key] + [json.dumps(q) for q in list(begun.values()) + list(done.values())], f)
    os.replace(log + '.new', log)
    if done or begun: print('goes on: %d of %d parts were tested, %d begun' % (len(done), len(parts), len(set(begun) - set(done))), flush=True)
    todo = [p for p in parts if p[0] not in done]; nxt = mp.Value('l', 0); lock = mp.Lock(); bad = mp.Event(); parent = os.getpid(); save = float(os.environ.get('SAVE', 30))
    def say(q):
        with lock, open(log, 'a') as f: keep([json.dumps(q)], f)
    def work():
        while not bad.is_set():
            with nxt.get_lock(): m = nxt.value; nxt.value += 1
            if m >= len(todo): return
            k, path = todo[m]; last = time.monotonic(); worst[0] = F(10)
            try:
                b = load('part-%d' % k); h = sha(b); q = begun.get(k); start = 0
                if q and q['sha'] == h: start = q['upto']; worst[0] = F(q['worst'])
                def tick(at):
                    nonlocal last
                    if os.getppid() != parent or bad.is_set(): os._exit(3)
                    if time.monotonic() - last > save: say(dict(part=k, sha=h, upto=at, worst=str(worst[0]))); last = time.monotonic()
                s = read(b, path, None, start, tick); say(dict(part=k, sha=h, seen=s, worst=str(worst[0])))
            except Exception as e: bad.set(); print('REFUSED in part %d: %s %s' % (k, type(e).__name__, e), flush=True); os._exit(1)
    ctx = mp.get_context('fork'); ps = [ctx.Process(target=work) for _ in range(procs)]
    for p in ps: p.start()
    for p in ps: p.join()
    if bad.is_set() or any(p.exitcode for p in ps): print('NOT ACCEPTED'); sys.exit(1)
    done = {}
    for x in open(log).read().split('\n')[1:]:
        if '"seen"' in x: q = json.loads(x); done[q['part']] = q
    for k, _ in parts:                   # every part has a whole test, of the bytes that are there now
        q = done[k]; assert sha(load('part-%d' % k)) == q['sha'], 'part %d changed after its test' % k
        total = [a + b for a, b in zip(total, q['seen'])]; worst[0] = min(worst[0], F(q['worst']))
    seen = total; assert seen[0] == 1 + seen[1]*(len(R) - 1)
    v = []
    for i in range(len(n)):
        a, b, p, q = n[i], n[(i+1) % len(n)], c[i], c[(i+1) % len(n)]; k = a[0]*b[1] - a[1]*b[0]; assert k > 0; v.append(((p*b[1] - q*a[1])/k, (a[0]*q - b[0]*p)/k))
    assert all(x*a[0] + y*a[1] <= k for x, y in v for a, k in zip(n, c)); A = sum(v[i-1][0]*v[i][1] - v[i-1][1]*v[i][0] for i in range(len(v)))/2
    print('ACCEPTED (%d branches with a flip): %d leaves (%d tested), %d branches, least forced length %.7f, goal %s, cover of area %.9f' % (*[seen[3], seen[0], seen[2], seen[1]], float(worst[0])**.5, float(goal), float(A/goal**2)))
main()

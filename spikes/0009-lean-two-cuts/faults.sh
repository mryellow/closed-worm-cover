#!/bin/bash
# faults.sh TWO.GZ [LEAF]: planted faults in one real leaf, the one with the least room unless another is named. The kernel has to find each one false, and to accept the leaf as it stands. Needs Const.olean and Leaf.olean.
cd "$(dirname "$0")" || exit 1; T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cp lean/Const.olean* lean/Leaf.olean* "$T"; L=$(cd ../../lean && lake env which lean)
python3 -B - "$1" "${2:-2876}" "$T" <<'P'
import copy, sys
sys.path.insert(0, '.'); sys.set_int_max_str_digits(0)
from whole import *
import whole
import gen
from gen import lean
name, at, T = sys.argv[1], int(sys.argv[2]), sys.argv[3]
p, R, items = next(x for i, x in enumerate(walk(name)) if i == at); l = convert(R, items); asis = lean(p, R, l); assert check(R, l) > 0
def put(name, leaf, imp='Leaf', n=1): open('%s/%s.lean' % (T, name), 'w').write('import %s\nopen Cut.Leaf\nset_option maxRecDepth 100000\ntheorem ok : checkAll %d [%s] = true := by decide +kernel\n' % (imp, n, leaf))
def edit(name, part, i, f):
    m = copy.deepcopy(l); m[part][i] = f(m[part][i]); s = lean(p, R, m); assert s != asis; put(name, s)
put('asis', asis); put('count', asis, n=2)
big = max(range(144), key=lambda j: l[3][j]); top = max(range(len(l[0])), key=lambda i: l[0][i][1])
edit('row-weight', 0, top, lambda q: (q[0], q[1]*99//100)); edit('row-none', 0, top, lambda q: (q[0], 0)); edit('place-less', 3, big, lambda w: w*99//100); edit('place-more', 3, big, lambda w: w*101//100); edit('place-huge', 3, big, lambda w: 2**47)
if l[1]: i = max(range(len(l[1])), key=lambda i: l[1][i][3]); edit('convexity', 1, i, lambda q: (*q[:3], q[3]*99//100)); edit('neighbour', 1, i, lambda q: (q[0], q[1] - 1 if q[1] > 1 else q[1] + 1, *q[2:]))
if l[2]: edit('width', 2, 0, lambda q: (q[0], q[1]*2))
m = lean(p, R, l); ent = str(gen.pack([[(i, j) for i, (x, s, k) in enumerate(p) for j in range(len(rows(k, x, s)))][i][1] | [(i, j) for i, (x, s, k) in enumerate(p) for j in range(len(rows(k, x, s)))][i][0] << 3 | w << 8 for i, w in l[0]], 52)); assert m.count(', %s, ' % ent) == 1; put('ghost-step', m.replace(', %s, ' % ent, ', %d, ' % (int(ent) | 31 << 3)))
i = 0; edit('far-neighbour', 1, i, lambda q: (q[0], 31, 31, q[3]))
used = {[(a) for a, (x, s, k) in enumerate(p) for _ in rows(k, x, s)][i] for i, _ in l[0]}; a = max(used); x, s, k = p[a]
def path(name, step): q = list(p); q[a] = step; f = lean(p, R, l); old = '⟨%d, %s, %d⟩' % (x, 'true' if s < 0 else 'false', KINDS.index(k)); new = '⟨%d, %s, %d⟩' % (step[0], 'true' if step[1] < 0 else 'false', KINDS.index(step[2])); assert old in f; put(name, f.replace(old, new))
path('angle', (x + 1, s, k)); path('mirror', (x, -s, k)); path('child', (x, s, 'V' if k != 'V' else 'H'))
for c, was, now in (('sine', S[F], S[F] + 2**22), ('side', W2*SC, W2*SC*999//1000), ('sum', M, M*1001//1000), ('limit', P, P*999//1000)):
    t = open('lean/Const.lean').read(); n = {'sine': 's16', 'side': 'rH', 'sum': 'bigM', 'limit': 'bigP'}[c]; old = 'def %s : Nat := %d\n' % (n, was); assert t.count(old) == 1
    open('%s/Const-%s.lean' % (T, c), 'w').write(t.replace(old, 'def %s : Nat := %d\n' % (n, now)))
P
[ $? = 0 ] || exit 1; cd "$T" || exit 1
for c in sine side sum limit; do mkdir $c; mv Const-$c.lean $c/Const.lean; cp "$OLDPWD/lean/Leaf.lean" $c; sed 's/x/x/' asis.lean > $c/Fault.lean; (cd $c; export LEAN_PATH=.; "$L" -o Const.olean Const.lean && "$L" -o Leaf.olean Leaf.lean && "$L" Fault.lean > ../$c.log 2>&1; echo $? > ../$c.exit); done
export LEAN_PATH=. L; ls *.lean | sed 's/.lean//' | xargs -P 2 -I{} sh -c 'nice "$L" {}.lean > {}.log 2>&1; echo $? > {}.exit'
bad=0; n=0; for f in *.exit; do k=${f%.exit}; n=$((n+1)); if [ $k = asis ]; then [ "$(cat $f)" = 0 ] && echo "asis: accepted, as it should be" || { echo "asis: REFUSED"; bad=1; }
  elif [ "$(cat $f)" != 0 ] && grep -qE "is false|\(kernel\) application type mismatch" $k.log; then echo "$k: refused"; else echo "$k: NOT REFUSED"; cut -c1-300 $k.log | head -3; bad=1; fi; done
echo "$n cases, bad: $bad"; [ $n = 19 ] || bad=1; exit $bad

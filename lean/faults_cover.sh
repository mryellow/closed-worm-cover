#!/bin/bash
# Planted faults in the smallest real part of the certificate with at least 3 leaves. The kernel must refuse each, and accept the part as it stands. Needs SmallCover.Sound built.
cd "$(dirname "$0")" || exit 1; export T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; export LEAN_PATH=$(lake env printenv LEAN_PATH) L=$(lake env which lean)
python3 -I - "$T" <<'P'
import re, sys, glob
T = sys.argv[1]; al = []
for f in glob.glob('SmallCover/Certificate/Part*.lean'): al += re.findall(r'theorem part(\w+) : Good (\[.*?\]) := good_of_check\n (.*?) \(by decide \+kernel\)', open(f).read(), re.S)
assert len(al) == 454; name, path, tree = min((p for p in al if p[2].count('.leaf') >= 3), key=lambda p: len(p[2])); print('part', name, 'with', tree.count('.leaf'), 'leaves')
lv = re.findall(r'\(\.leaf (\d+) (\d+) (\d+) (\d+)\)', tree); w, o, p, q = map(int, lv[1]); n = 0
def put(case, path=path, tree=tree, same=False):
    global n; assert ((path, tree) == PQ) == same, case; n += 1
    open('%s/%s.lean' % (T, case), 'w').write('import SmallCover.Sound\nopen SmallCover\nset_option maxRecDepth 100000\ntheorem ok : Good %s := good_of_check\n %s (by decide +kernel)\n#print axioms ok\n' % (path, tree))
PQ = (path, tree); leaf = lambda *a: tree.replace('(.leaf %d %d %d %d)' % (w, o, p, q), '(.leaf %d %d %d %d)' % a)
put('asis', same=True); put('no-weights', tree=leaf(0, 0, p, q)); put('weight', tree=leaf(w ^ (w & 65535) | (1 if w & 65535 != 1 else 9), o, p, q))
ds = [o >> 6*i & 63 for i in range(64)]; en = lambda d: sum(x << 6*i for i, x in enumerate(d))
put('exchanged', tree=leaf(w, en(ds[:2] + [ds[3], ds[2]] + ds[4:]), p, q)); put('twice', tree=leaf(w, en(ds[:2] + [ds[1]] + ds[3:]), p, q)); put('rotated', tree=leaf(w, en(ds[1:]), p, q))
put('centre', tree=leaf(w, o, q, p)); put('centre-zero', tree=leaf(w, o, 0, 0))
st = re.findall(r'⟨[^⟩]*⟩', path); assert len(st) > 1
put('step-left-out', path='[%s]' % ', '.join(st[1:])); a = re.sub(r', (\d+), (\d)⟩$', lambda m: ', %s, %d⟩' % (m[1], (int(m[2]) + 1) % 4), st[0]); put('relation', path='[%s]' % ', '.join([a] + st[1:]))
a = re.sub(r'true|false', lambda m: 'false' if m[0] == 'true' else 'true', st[0]); put('flip', path='[%s]' % ', '.join([a] + st[1:])); a = re.sub(r', \d+, (\d)⟩$', r', 9000, \1⟩', st[0]); put('out-of-range', path='[%s]' % ', '.join([a] + st[1:]))
m = re.search(r'\.turn (\w+) (\d+) (\d+)', tree); put('turn', tree=tree.replace(m[0], '.turn %s %d %s' % (m[1], (int(m[2]) + 1) % 4, m[3]), 1)); open(T + '/n', 'w').write(str(n))
P
cd "$T" || exit 1; ls *.lean | sed 's/.lean//' | xargs -P "${JOBS:-2}" -I{} sh -c 'nice "$L" {}.lean > {}.log 2>&1; echo $? > {}.exit'
bad=0; k=0; for f in *.exit; do c=${f%.exit}; k=$((k+1)); if [ $c = asis ]; then [ "$(cat $f)" = 0 ] && ! grep -q sorry $c.log && echo "asis: accepted" || { echo "asis: REFUSED"; head -5 $c.log; bad=1; }
  elif grep -q "is false\|evaluates to\|evaluated to" $c.log; then echo "$c: refused"; else echo "$c: NOT REFUSED"; head -3 $c.log; bad=1; fi; done
[ "$k" = "$(cat n)" ] && [ "$k" = 13 ] || { echo "$k cases ran, not 13"; bad=1; }; exit $bad

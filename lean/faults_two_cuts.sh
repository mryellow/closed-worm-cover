#!/bin/bash
# Planted faults in a real part of the certificate, and in a sine. The kernel must refuse each and prove that its check is false, and accept the part as it stands. Needs TwoCuts.Sound built. LEAN and LEAN_PATH may be given. CASES='asis|sine' runs only those.
cd "$(dirname "$0")" || exit 1; export T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; [ -n "$LEAN" ] || export LEAN_PATH=$(lake env printenv LEAN_PATH) LEAN=$(lake env which lean)
export LEAN=$(realpath "$LEAN") LEAN_PATH=$(echo "$LEAN_PATH" | tr ':' '\n' | sed '/^$/d' | xargs realpath | paste -sd:)
python3 -I - "$T" <<'P'
import re, sys, glob
T = sys.argv[1]; al = []
for f in glob.glob('TwoCuts/Certificate/Part*.lean'): al += re.findall(r'theorem part(\d+) : Closed (\[.*?\]) := closed_of_check\n (.*?) \(by decide \+kernel\)', open(f).read(), re.S)
assert len(al) == 1315 and sum(p[2].count('.leaf') for p in al) == 6750
leaves = lambda t: [tuple(map(int, m)) for m in re.findall(r'\(\.leaf (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)\)', t)]
un = lambda r, n, b: [r >> b*i & 2**b - 1 for i in range(n)]; pk = lambda l, b: sum(e << b*i for i, e in enumerate(l))
fit = lambda l: l[0] > 1 and l[2] > 0 and l[4] > 0; name, path, tree = min((p for p in al if p[2].count('.leaf') >= 3 and any(map(fit, leaves(p[2])))), key=lambda p: (len(p[2]), p[0]))
L = next(filter(fit, leaves(tree))); nr, r, ns, s, nd, d, b, w = L; R = un(r, nr, 52); S = un(s, ns, 66); D = un(d, nd, 51); W = un(w, 144, b); n = 0; PQ = (path, tree); print('part', name, 'with', tree.count('.leaf'), 'leaves')
end = lambda same, e: '#print axioms ok\n' if same else 'theorem no : %s = false := by decide +kernel\n#print axioms no\n' % e
def put(case, path=None, tree=None, same=False):
    global n; path = path or PQ[0]; tree = tree or PQ[1]; assert ((path, tree) == PQ) == same, case; n += 1
    open('%s/%s.lean' % (T, case), 'w').write('import TwoCuts.Sound\nopen TwoCuts\nset_option maxRecDepth 100000\ntheorem ok : Closed %s := closed_of_check\n %s (by decide +kernel)\n%s' % (path, tree, end(same, 'check %s %s' % (tree, path))))
def leaf(case, **k):
    v = dict(zip('nr r ns s nd d b w'.split(), L)); v.update(k); put(case, tree=tree.replace('(.leaf %s)' % ' '.join(map(str, L)), '(.leaf %s)' % ' '.join(map(str, v.values())), 1))
big = lambda l, z: max(range(len(l)), key=lambda i: l[i] >> z); g = big(R, 8); swap = lambda l, i, e: l[:i] + [e] + l[i + 1:]
put('asis', same=True); leaf('no-weights', nr=0, ns=0, nd=0, w=0); leaf('row-weight', r=pk(swap(R, g, R[g] & 255 | (R[g] >> 8)*9//10 << 8), 52)); leaf('row-left-out', nr=nr - 1, r=pk(R[:g] + R[g + 1:], 52))
leaf('row-too-heavy', r=pk(swap(R, g, R[g] & 255 | 2**44 - 1 << 8), 52)); leaf('row-of-another-step', r=pk(swap(R, g, R[g] ^ 8), 52)); leaf('row-past-the-path', r=pk(swap(R, g, R[g] | 31 << 3), 52)); leaf('row-of-another-relation', r=pk(swap(R, g, R[g] ^ 1), 52))
h = big(S, 22); leaf('convexity-left-out', ns=ns - 1, s=pk(S[:h] + S[h + 1:], 66)); leaf('convexity-elsewhere', s=pk(swap(S, h, S[h] ^ 64), 66)); leaf('convexity-too-wide', s=pk(swap(S, h, S[h] | 1023 << 12), 66))
leaf('places-left-out', w=0); q = big(W, 0); leaf('place-left-out', w=pk(swap(W, q, 0), b)); leaf('places-turned', w=pk(W[1:] + W[:1], b)); q = big(D, 7); leaf('widths-heavier', d=pk(swap(D, q, D[q] & 127 | 2**43 << 7), 51))
st = re.findall(r'⟨[^⟩]*⟩', path); assert len(st) > 2; row = R[g] >> 3 & 31; sub = lambda f, i: '[%s]' % ', '.join(st[:i] + [f(st[i])] + st[i + 1:]); us = min(row, len(st) - 1)
put('step-left-out', path='[%s]' % ', '.join(st[:us] + st[us + 1:])); put('step-angle', path=sub(lambda e: re.sub(r'⟨(\d+)', lambda m: '⟨%d' % ((int(m[1]) + 48) % 2304), e), us)); put('step-sign', path=sub(lambda e: e.replace('true', 'TRUE').replace('false', 'true').replace('TRUE', 'false'), us))
put('step-child', path=sub(lambda e: re.sub(r'(\d)⟩', lambda m: '%d⟩' % ((int(m[1]) + 1) % 6), e), us)); m = re.search(r'\.turn (\d+) (\w+)', tree); put('turn-angle', tree=tree.replace(m[0], '.turn %d %s' % ((int(m[1]) + 288) % 2304, m[2]), 1))
# a row number past the last of its child, in another part: one leaf, whose heaviest row is that of a child W
def alone(p):
    l = leaves(p[2]); st = re.findall(r'(\d)⟩', p[1]); return p[2].startswith('(.leaf') and l[0][0] and (lambda R: (R[big(R, 8)] >> 3 & 31) < len(st) and st[R[big(R, 8)] >> 3 & 31] == '0')(un(l[0][1], l[0][0], 52))
name, path, tree = min(filter(alone, al), key=lambda p: (len(p[2]), p[0])); L = leaves(tree)[0]; R = un(L[1], L[0], 52); g = big(R, 8); PQ = (path, tree); assert R[g] & 7 == 0; print('part', name, 'with 1 leaf')
put('row-asis', same=True); leaf('row-past-its-child', r=pk(swap(R, g, R[g] | 7), 52))
for case, e in (('sine', 'good 544 (cA + 2)'), ('sine-asis', 'good 544 cA')): n += 1; open('%s/%s.lean' % (T, case), 'w').write('import TwoCuts.Sines\nopen TwoCuts\ntheorem ok : %s = true := by decide +kernel\n%s' % (e, end('asis' in case, e)))
open(T + '/n', 'w').write(str(n))
P
[ -f "$T/n" ] || exit 1; cd "$T" || exit 1; ls *.lean | sed 's/.lean//' | grep -xE "${CASES:-.*}" | tee ran | xargs -P "${JOBS:-2}" -I{} sh -c 'nice "$LEAN" -j1 {}.lean > {}.log 2>&1; echo $? > {}.exit'
bad=0; k=0; for f in *.exit; do c=${f%.exit}; k=$((k+1)); case $c in *asis) [ "$(cat $f)" = 0 ] && grep -q "axioms" $c.log && ! grep -q sorry $c.log && echo "$c: accepted" || { echo "$c: REFUSED"; head -5 $c.log; bad=1; };;
  *) if [ "$(cat $f)" != 0 ] && [ "$(grep -c "error" $c.log)" = 1 ] && grep -q "'no' \(depends on\|does not depend on\)" $c.log && ! grep -q sorry $c.log; then echo "$c: refused, its check is false"; else echo "$c: NOT REFUSED"; head -3 $c.log; bad=1; fi;; esac; done
[ "$k" = "$(wc -l < ran)" ] && { [ -n "$CASES" ] || { [ "$k" = "$(cat n)" ] && [ "$k" = 24 ]; }; } || { echo "$k cases ran, not 24"; bad=1; }; exit $bad

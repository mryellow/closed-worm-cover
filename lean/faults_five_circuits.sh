#!/bin/bash
# Planted faults in real parts of the certificate, and in a sine. The kernel must refuse each and prove that its check is false, and accept the parts as they stand. Needs FiveCircuits.Sound built. LEAN and LEAN_PATH may be given. CASES='asis|sine' runs only those.
cd "$(dirname "$0")" || exit 1; export T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; [ -n "$LEAN" ] || export LEAN_PATH=$(lake env printenv LEAN_PATH) LEAN=$(lake env which lean)
export LEAN=$(realpath "$LEAN") LEAN_PATH=$(echo "$LEAN_PATH" | tr ':' '\n' | sed '/^$/d' | xargs realpath | paste -sd:)
python3 -I - "$T" <<'P'
import re, sys, glob
T = sys.argv[1]; al = []; n = 0
for f in glob.glob('FiveCircuits/Certificate/Part*.lean'): al += re.findall(r'theorem part(\d+) : Closed (\d) (\[.*?\]) := closed_of_check\n (.*?) \(by decide \+kernel\)', open(f).read(), re.S)
assert len(al) == 3704 and sum(p[3].count('.leaf') for p in al) == 23858
leaves = lambda t: [tuple(map(int, m)) for m in re.findall(r'\(\.leaf (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\d+)\)', t)]
un = lambda r, n, b: [r >> b*i & 2**b - 1 for i in range(n)]; pk = lambda l, b: sum(e << b*i for i, e in enumerate(l)); big = lambda l, z: max(range(len(l)), key=lambda i: l[i] >> z); swap = lambda l, i, e: l[:i] + [e] + l[i + 1:]
end = lambda same, e: '#print axioms ok\n' if same else 'theorem no : %s = false := by decide +kernel\n#print axioms no\n' % e
def use(p, what): global PQ, L, R, S, D, W; PQ = (p[1], p[2], p[3]); print('part', p[0], 'with', p[3].count('.leaf'), 'leaves:', what)
def open_leaf(l): global L, R, S, D, W; L = l; R = un(l[1], l[0], 54); S = un(l[3], l[2], 66); D = un(l[5], l[4], 51); W = un(l[7], 144, l[6])
def put(case, m=None, path=None, tree=None, same=False):
    global n; q = (m or PQ[0], path or PQ[1], tree or PQ[2]); assert (q == PQ) == same, case; n += 1
    open('%s/%s.lean' % (T, case), 'w').write('import FiveCircuits.Sound\nopen FiveCircuits\nset_option maxRecDepth 100000\ntheorem ok : Closed %s %s := closed_of_check\n %s (by decide +kernel)\n%s' % (*q, end(same, 'check %s %s %s' % (q[0], q[2], q[1]))))
def leaf(case, **k):
    v = dict(zip('nr r ns s nd d b w'.split(), L)); v.update(k); put(case, tree=PQ[2].replace('(.leaf %s)' % ' '.join(map(str, L)), '(.leaf %s)' % ' '.join(map(str, v.values())), 1))
rows = lambda case, l: leaf(case, nr=len(l), r=pk(l, 54)); names = lambda path: re.findall(r'⟨[^⟩]*⟩', path); less = lambda e, a, b: e & 1023 | (e >> 10)*a//b << 10
# 1. every kind of entry of a leaf, and every part of a step
use(min((p for p in al if p[3].count('.leaf') >= 3 and any(l[0] > 1 and l[2] > 0 and l[4] > 0 for l in leaves(p[3]))), key=lambda p: (len(p[3]), p[0])), 'its rows, convexities, places, widths and steps')
open_leaf(next(l for l in leaves(PQ[2]) if l[0] > 1 and l[2] > 0 and l[4] > 0)); b = L[6]; g = max((i for i in range(len(R)) if R[i] >> 5 & 31 != 31 and R[i] & 31 == 0), key=lambda i: R[i] >> 10)
put('asis', same=True); leaf('no-weights', nr=0, ns=0, nd=0, w=0); rows('row-weight', swap(R, g, less(R[g], 3, 4))); rows('row-left-out', R[:g] + R[g + 1:]); rows('row-too-heavy', swap(R, g, R[g] & 1023 | 2**44 - 1 << 10))
rows('row-of-another-step', swap(R, g, R[g] ^ 32)); rows('row-past-the-path', swap(R, g, R[g] & ~(31 << 5) | 30 << 5)); rows('row-of-another-relation', swap(R, g, R[g] | 1)); rows('row-past-its-child', swap(R, g, R[g] | 7))
h = big(S, 22); leaf('convexity-left-out', ns=len(S) - 1, s=pk(S[:h] + S[h + 1:], 66)); leaf('convexity-elsewhere', s=pk(swap(S, h, S[h] ^ 64), 66)); leaf('convexity-too-wide', s=pk(swap(S, h, S[h] | 1023 << 12), 66))
leaf('places-left-out', w=0); q = big(W, 0); leaf('place-left-out', w=pk(swap(W, q, 0), b)); leaf('places-turned', w=pk(W[1:] + W[:1], b)); q = big(D, 7); leaf('widths-heavier', d=pk(swap(D, q, D[q] & 127 | 2**43 << 7), 51))
before = PQ[2][:PQ[2].index('(.leaf %s)' % ' '.join(map(str, L)))]; deep = re.sub(r'\(\.leaf[^)]*\)', '', before); deep = deep.count('(') - deep.count(')')          # a leaf counts the steps from the end of its own path, which has the branches of the part too
st = names(PQ[1]); us = max(((e >> 5 & 31) - deep, e >> 10) for e in R if 31 > (e >> 5 & 31) >= deep and e & 31 == 0)[0]; assert deep > 0 and len(st) > us >= 0; sub = lambda f, i: '[%s]' % ', '.join(st[:i] + [f(st[i])] + st[i + 1:]); flip = lambda e: e.replace('true', 'TRUE').replace('false', 'true').replace('TRUE', 'false'); angle = lambda d: lambda e: re.sub(r'⟨(\d+)', lambda m: '⟨%d' % ((int(m[1]) + d) % 2304), e)
put('step-left-out', path='[%s]' % ', '.join(st[:us] + st[us + 1:])); put('step-angle', path=sub(angle(48), us)); put('step-sign', path=sub(flip, us)); put('step-child', path=sub(lambda e: re.sub(r'(\d)⟩', lambda m: '%d⟩' % ((int(m[1]) + 1) % 6), e), us))
m = re.search(r'\.turn (\d+) (\w+)', PQ[2]); put('turn-angle', tree=PQ[2].replace(m[0], '.turn %d %s' % ((int(m[1]) + 288) % 2304, m[2]), 1))
# 2. a row of the four ends: the relation, the angle, the sign, and one that is not before the first child
ends = lambda l: [e for e in un(l[1], l[0], 54) if e >> 5 & 31 == 31]
use(min((p for p in al if p[3].startswith('(.leaf') and (lambda l: ends(l) and max(e >> 10 for e in un(l[1], l[0], 54)) == max(e >> 10 for e in ends(l)))(leaves(p[3])[0])), key=lambda p: (len(p[3]), p[0])), 'a row of the four ends'); open_leaf(leaves(PQ[2])[0]); g = big(R, 10); assert R[g] >> 5 & 31 == 31 and (R[g] & 31) >> 2 < int(PQ[0])
put('end-asis', same=True); rows('end-left-out', R[:g] + R[g + 1:]); rows('end-weight', swap(R, g, less(R[g], 3, 2))); rows('end-angle', swap(R, g, R[g] ^ 1)); rows('end-sign', swap(R, g, R[g] ^ 2)); rows('end-of-the-first-child', swap(R, g, R[g] & ~28 | int(PQ[0]) << 2)); put('end-start', m='1')
# 3. a child that is ruled out: by another step, and by the four ends; the mark at a child that is not
def ruled(p, why): t = re.fullmatch(r'\(\.turn (\d+) (\w+)\n (.*)\)', p[3], re.S); k = t and t[3].split('\n '); return k and len(k) == 6 and all(e.startswith('(.leaf') or e == '.out' for e in k) and any(e.startswith('(.leaf') for e in k) and why(int(t[1]), k)
kids = lambda t: re.fullmatch(r'\(\.turn (\d+) (\w+)\n (.*)\)', t, re.S)
use(min((p for p in al if ruled(p, lambda x, k: x % 1152 and k[0] == '.out' and '.out' not in k[1:])), key=lambda p: (len(p[3]), p[0])), 'a child W that another step rules out'); t = kids(PQ[2]); x = int(t[1]); k = t[3].split('\n '); st = names(PQ[1]); s = [i for i, e in enumerate(st) if int(re.match(r'⟨(\d+)', e)[1]) % 1152 == x % 1152 and not e.endswith(' 0⟩')]; assert len(s) == 1
tree = lambda x, k: '(.turn %d %s\n %s)' % (x, t[2], '\n '.join(k)); put('out-asis', path=None, same=True); put('out-of-a-leaf', tree=tree(x, k[:1] + ['.out'] + k[2:])); alone = lambda case, path, same=False: only(case, PQ[0], path, same)
def only(case, m, path, same): global n; n += 1; open('%s/%s.lean' % (T, case), 'w').write('import FiveCircuits.Sound\nopen FiveCircuits\ntheorem ok : Closed %s %s := close_out (by decide +kernel)\n%s' % (m, path, end(same, 'ruled %s %s' % (m, path))))
here = '⟨%d, %s, 0⟩' % (x, t[2]); P = lambda st: '[%s]' % ', '.join([here] + st); w = st[s[0]]; alone('w-asis', P(st), True); alone('w-with-no-such-step', P(st[:s[0]] + st[s[0] + 1:])); alone('w-beside-w', P(swap(st, s[0], w[:-2] + '0⟩'))); alone('w-at-another-angle', P(swap(st, s[0], angle(1)(w))))
only('first-asis', 3, '[⟨1152, true, 2⟩, ⟨0, false, 3⟩]', True); only('first-itself', 3, '[⟨1152, true, 3⟩, ⟨0, false, 3⟩]', False); only('first-elsewhere', 3, '[⟨576, true, 2⟩, ⟨0, false, 3⟩]', False)
# 4. the half turn of a step. For the children 0 and 1, whose relations are two parallel sides, it changes nothing, so the leaf is one whose heaviest row is that of another child
def slanted(p):
    if not p[3].startswith('(.leaf'): return False
    l = leaves(p[3])[0]; R = un(l[1], l[0], 54); e = R and R[big(R, 10)]; st = names(p[2]); return R and e & 31 == 0 and (e >> 5 & 31) < len(st) and int(st[e >> 5 & 31][-2]) > 1
use(min(filter(slanted, al), key=lambda p: (len(p[3]), p[0])), 'the half turn of a step'); st = names(PQ[1]); open_leaf(leaves(PQ[2])[0]); us = R[big(R, 10)] >> 5 & 31; put('turned-asis', same=True); put('turned-step', path=sub(angle(1152), us)); put('turned-sign', path=sub(flip, us)); put('turned-child', path=sub(lambda e: e[:-2] + '1⟩', us))
for case, e in (('sine', 'good 560 (cA + 2)'), ('sine-asis', 'good 560 cA')): n += 1; open('%s/%s.lean' % (T, case), 'w').write('import FiveCircuits.Facts\nopen FiveCircuits TwoCuts\ntheorem ok : %s = true := by decide +kernel\n%s' % (e.replace('cA', 'FiveCircuits.cA'), end('asis' in case, e.replace('cA', 'FiveCircuits.cA'))))
open(T + '/n', 'w').write(str(n))
P
[ -f "$T/n" ] || exit 1; cd "$T" || exit 1; ls *.lean | sed 's/.lean//' | grep -xE "${CASES:-.*}" | tee ran | xargs -P "${JOBS:-2}" -I{} sh -c 'nice "$LEAN" -j1 {}.lean > {}.log 2>&1; echo $? > {}.exit'
bad=0; k=0; for f in *.exit; do c=${f%.exit}; k=$((k+1)); case $c in *asis) [ "$(cat $f)" = 0 ] && grep -q "axioms" $c.log && ! grep -q sorry $c.log && echo "$c: accepted" || { echo "$c: REFUSED"; head -5 $c.log; bad=1; };;
  *) if [ "$(cat $f)" != 0 ] && [ "$(grep -c "error" $c.log)" = 1 ] && grep -q "'no' \(depends on\|does not depend on\)" $c.log && ! grep -q sorry $c.log; then echo "$c: refused, its check is false"; else echo "$c: NOT REFUSED"; head -3 $c.log | cut -c1-400; bad=1; fi;; esac; done
[ "$k" = "$(wc -l < ran)" ] && { [ -n "$CASES" ] || [ "$k" = "$(cat n)" ]; } || { echo "$k cases ran, not $(cat n)"; bad=1; }; echo "$k cases, exit $bad"; exit $bad

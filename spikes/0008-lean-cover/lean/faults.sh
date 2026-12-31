#!/bin/bash
# Planted faults in one real leaf. The kernel must find each one false, and accept the leaf as it stands. `zero` hides a wrong order behind a vector of length 0:
# `zero-let-through` shows that a check without the rule on weights would accept it. Needs Leaf.olean and Data.lean.
cd "$(dirname "$0")" || exit 1; T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cp Leaf.olean* "$T"; L=$(cd ../../../lean && lake env which lean)
python3 -I - "$T" <<'P'
import re, sys
T = sys.argv[1]; leaf = open('Data.lean').read().split('[\n', 1)[1].split('\n')[30].rstrip(',]')+'⟩'*0; m = re.fullmatch(r'⟨\[(.*)\], \[(.*)\], (\d+), (\d+), (\d+)⟩', leaf)
st = [re.fullmatch(r'⟨(\w+), (\d+), (\d+), (\d+), (\d+)⟩', s).groups() for s in re.findall(r'⟨[^⟩]*⟩', m[1])]; o = m[2].split(', '); zx, zy, R = m.groups()[2:]
def put(name, st=st, o=o, zx=zx, zy=zy, R=R, n=1, imp='Leaf'):
    s = '⟨[%s], [%s], %s, %s, %s⟩' % (', '.join('⟨%s⟩' % ', '.join(s) for s in st), ', '.join(o), zx, zy, R); assert (s == leaf) == (name in ('asis', 'count', 'goal'))
    open('%s/%s.lean' % (T, name), 'w').write('import %s\nopen Cover.Leaf\nset_option maxRecDepth 100000\ntheorem ok : checkAll %d [%s] = true := by decide +kernel\n' % (imp, n, s))
def step(i, v): s = list(st[2]); assert s[i] != v; s[i] = v; return st[:2] + [tuple(s)] + st[3:]
put('asis'); put('weight', st=step(4, '1')); put('noweight', st=step(4, '0')); put('quarter', st=step(1, str((int(st[2][1]) + 1) % 4))); put('turn', st=step(2, str(8192 - int(st[2][2]))))
put('flip', st=step(0, 'false' if st[2][0] == 'true' else 'true')); put('relation', st=step(3, str((int(st[2][3]) + 1) % 4))); put('centre', zx=str(2**100 - (int(zx) - 2**100) + 2**78)); put('radius', R=str(int(R) + 1)); put('small', R=str(int(R)*9//10))
put('exchanged', o=o[:7] + [o[8], o[7]] + o[9:]); put('twice', o=o[:7] + [o[6]] + o[8:]); put('left-out', o=o[:-1]); put('rotated', o=o[5:] + o[:5]); k = str(3*len(st)); z = [(*st[0][:4], '0')]; hid = o[:3] + [o[4], k, str(int(k) + 1), str(int(k) + 2), o[3]] + o[5:]
def zero(name, imp): put(name, st=st + z, o=hid, imp=imp)
put('early', o=o[:3] + [o[4], o[3]] + o[5:]); zero('zero', 'Leaf'); zero('zero-let-through', 'Open'); put('count', n=2); put('goal', imp='Goal')
P
sed 's/^def goal : Nat := 9850/def goal : Nat := 9999/' Leaf.lean > "$T/Goal.lean"; cmp -s Leaf.lean "$T/Goal.lean" && { echo "goal: nothing was changed"; exit 1; }
sed 's/Nat.ble 1 t.w && //' Leaf.lean > "$T/Open.lean"; cmp -s Leaf.lean "$T/Open.lean" && { echo "zero: nothing was changed"; exit 1; }
cd "$T"; export LEAN_PATH=. L; "$L" -o Goal.olean Goal.lean && "$L" -o Open.olean Open.lean || exit 1
ls *.lean | grep -v 'Goal\|Open' | sed 's/.lean//' | xargs -P "${JOBS:-2}" -I{} sh -c 'nice "$L" {}.lean > {}.log 2>&1; echo $? > {}.exit'
bad=0; n=0; for f in *.exit; do k=${f%.exit}; n=$((n+1)); if [ "$k" = asis ] || [ "$k" = zero-let-through ]; then [ "$(cat $f)" = 0 ] && echo "$k: accepted, as it should be" || { echo "$k: REFUSED"; bad=1; }
  elif grep -q "is false" "$k.log"; then echo "$k: refused"; else echo "$k: NOT REFUSED"; head -3 "$k.log"; bad=1; fi; done
[ $n = 19 ] || { echo "$n cases ran, not 19"; bad=1; }; exit $bad

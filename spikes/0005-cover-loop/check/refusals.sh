#!/bin/bash
# Spoils a good certificate in several ways; each must be refused. Usage: refusals.sh <good dir> <work dir>
c=$(cd "$(dirname "$0")" && pwd)/target/release/tree-check; bad=0
try() { local d=$2; if timeout 100 $c $d 1 >$d.out 2>&1; then echo "NOT REFUSED: $1"; bad=1; else echo "refused: $1 ($(grep -m1 -o -E 'REFUSED.{0,60}|panicked.*|children|No such file' $d.out | head -c 70))"; fi; }
new() { rm -rf $2/$1; cp -r $good $2/$1; echo $2/$1; }; good=$1; w=$2
$c $good 1 | cut -c1-40
d=$(new higher $w); sed -i '1s/.*/9999/' $d/shape.txt; try "a higher goal" $d
d=$(new smaller $w); python3 - $d <<'P'
import sys; p=sys.argv[1]+'/shape.txt'; l=open(p).read().split('\n'); q=l[1].split(); q[2]=str(int(int(q[2])*0.99)); l[1]=' '.join(q); open(p,'w').write('\n'.join(l))
P
try "one edge moved in by 1%" $d
d=$(new missing $w); rm $d/part-7; try "a missing part" $d
d=$(new swapped $w); mv $d/part-3 $d/x; mv $d/part-4 $d/part-3; mv $d/x $d/part-4; try "two parts swapped" $d
d=$(new cut $w); truncate -s -5 $d/part-5; try "a part cut short" $d
d=$(new extra $w); printf '\0' >> $d/part-5; try "a byte too many" $d
d=$(new byte $w); python3 - $d <<'P'
import sys; p=sys.argv[1]+'/part-9'; b=bytearray(open(p,'rb').read()); i=b.index(b'\x01'); b[i+3]^=0x04; open(p,'wb').write(b)
P
try "a turn changed" $d
exit $bad

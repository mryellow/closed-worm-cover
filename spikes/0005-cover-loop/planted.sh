#!/bin/bash
# Plants one fault at a time in a copy of the library and asks that a check fails. Usage: planted.sh <work dir>
here=$(cd "$(dirname "$0")" && pwd); w=$1; n=0; miss=0
plant() { local d=$w/f$1; mkdir -p $d; cp -r $here/{Cargo.toml,src,tests} $d/; mkdir -p $d/check; cp -r $here/check/{Cargo.toml,src} $d/check/; python3 - "$d/src/lib.rs" "$3" "$4" <<'P' || { echo "fault $1 not planted"; exit 2; }
import sys; p,a,b=sys.argv[1:]; t=open(p).read(); assert t.count(a)==1,(a,t.count(a)); open(p,'w').write(t.replace(a,b))
P
  if (cd $d && CARGO_TARGET_DIR=$d/target cargo test --release $2 >out.txt 2>&1); then echo "fault $1 MISSED ($2)"; return 1; elif grep -q "test result: FAILED" $d/out.txt; then echo "fault $1 caught by $2"; else echo "fault $1 did not build"; return 1; fi; }
plant 1 c1 '(usize::MAX, 1e-13)' '(usize::MAX, 1e-3)' & plant 2 c4_slopes '-= l * w * f.lam * f.mu[i] * back[x]' '-= 1.1 * l * w * f.lam * f.mu[i] * back[x]' &
plant 3 c5 'dg * x.sin()).min(g).min(h)' 'dg * x.sin()).min(g).min(h) * 1.02' & wait
plant 4 c3 'g[j + 2] += TURN * cross(v, d);' 'g[j + 2] -= TURN * cross(v, d);' & plant 5 c4_slopes 'g[j][0] -= (w * w - u * u) / 2.0;' 'g[j][0] += (w * w - u * u) / 2.0;' & wait

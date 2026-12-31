#!/bin/bash
# build.sh [NAME ..]: compiles the named files at the same time, or with no name everything, in order. It can be killed at any moment, and the same command goes on.
# A file is skipped if NAME.done holds the hash of its text, of Lean's version and of the .done of what it imports. That is written only after Lean has accepted the
# file and its .olean is in place. One build runs at a time. JOBS (2) files at a time, LIMIT (600) seconds for each, SHOW (6000) bytes of each log.
cd "$(dirname "$0")" || exit 1; exec 9> build.lock; flock -n 9 || { echo "a build is running already, or its last file is still being compiled"; exit 1; }
export LEAN_PATH=.:$(cd ../../../lean && lake env printenv LEAN_PATH) L=$(cd ../../../lean && lake env which lean) V=$(cat ../../../lean/lean-toolchain ../../../lean/lake-manifest.json | sha256sum)
one() { n=$1; [ -f "$n.lean" ] || { echo "== $n: there is no $n.lean"; return 1; }; deps=
  for i in $(sed -n 's/^public import \([A-Za-z]*\)$/\1/p' "$n.lean"); do [ -f "$i.lean" ] || continue; [ -f "$i.done" ] || { echo "== $n: $i has to be compiled first"; return 1; }; deps+=$(cat "$i.done"); done
  key=$( (echo "$V $deps"; cat "$n.lean") | sha256sum | cut -d' ' -f1)
  [ -f "$n.olean" ] && [ "$(cat "$n.done" 2>/dev/null)" = "$key" ] && { echo "== $n: done before"; return 0; }
  rm -f "$n.done"; TIMEFORMAT="%R s, of the processor %U s"; t=$( { time nice -n 10 timeout --foreground "${LIMIT:-600}" "$L" -o "$n.new.olean" "$n.lean" > "$n.log" 2>&1; } 2>&1; exit $?); r=$?
  [ $r = 0 ] && mv "$n.new.olean.server" "$n.olean.server" && mv "$n.new.olean.private" "$n.olean.private" && mv "$n.new.olean" "$n.olean" && rm -f "$n".new.ir* && echo "$key" > "$n.done.new" && mv "$n.done.new" "$n.done"
  echo "== $n: exit $r, $t"; head -c "${SHOW:-6000}" "$n.log"; return $r; }
export -f one; some() { printf '%s\n' "$@" | xargs -P "${JOBS:-2}" -I{} bash -c 'one {}'; }
if [ $# -gt 0 ]; then some "$@"; else some Plane Walk Leaf && some Round Mean Shift Data && some Length Sample; fi

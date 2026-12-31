#!/bin/bash
# build.sh NAME ..: compiles lean/NAME.lean for each name, JOBS (1) at a time, LIMIT (1500) seconds each, and waits up to 10 minutes for NEED (2500) MB of free memory. What a file imports has to be compiled before. Needs lean/ of the repository built.
cd "$(dirname "$0")/lean" || exit 1; export LEAN_PATH=.:$(cd ../../../lean && lake env printenv LEAN_PATH) L=$(cd ../../../lean && lake env which lean)
one() { for i in $(seq 60); do [ $(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo) -ge "${NEED:-2500}" ] && break; sleep 10; done
  TIMEFORMAT="%R s, of the processor %U s"; t=$( { time nice timeout --foreground "${LIMIT:-1500}" "$L" -o "$1.new.olean" "$1.lean" > "$1.log" 2>&1; } 2>&1; exit $?); r=$?
  [ $r = 0 ] && for x in .server .private ""; do mv "$1.new.olean$x" "$1.olean$x"; done; rm -f "$1".new.ir*; echo "== $1: exit $r, $t"; cut -c1-"${WIDE:-600}" "$1.log" | head -"${LINES_MAX:-60}"; return $r; }
export -f one; printf '%s\n' "$@" | xargs -P "${JOBS:-1}" -I{} bash -c 'one {}'

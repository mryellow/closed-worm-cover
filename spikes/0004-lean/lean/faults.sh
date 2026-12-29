#!/bin/bash
# Three planted faults in Time.lean. The kernel must find each one false.
P=.:$(lake env printenv LEAN_PATH); bad=0
t() { sed "$2" Time.lean > "$1.lean"; cmp -s Time.lean "$1.lean" && { echo "$1: nothing was changed"; bad=1; }
  if LEAN_PATH=$P lean "$1.lean" 2>&1 | grep -q "^is false"; then echo "$1: refused"; else echo "$1: NOT REFUSED"; bad=1; fi; rm "$1.lean"; }
t FaultWeight '5s/\[(\([0-9]*\),/[(1,/'                                  # weights that do not add to 1
t FaultWide '5s/, \([0-9]*\)⟩/, 1048576⟩/'                               # a box four times as wide in the angle
t FaultOrder '5s/\[\([0-9]*\), \([0-9]*\), \([0-9]*\),/[\1, \3, \2,/'    # two items of a list exchanged
exit $bad

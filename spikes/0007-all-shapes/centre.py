"""Covers with a centre: a bound in one variable (ARGUMENT.md, section 4).

  python3 centre.py            least hull of the disc, the segment and the rectangle 0.1727 by 0.3273 about one centre, over the angle
  python3 centre.py fault      a planted fault: the check must fail

If S = -S holds K it holds (K - K)/2 about its own centre, so only the angle between the segment and the rectangle is free.
The step is allowed for by a slope bound: turning the rectangle by d moves its corners by at most 0.1851 d, and a hull H grows by
at most perimeter(H) e + pi e^2 when its points move by e. Floating point; rounding is not covered."""
import sys
import numpy as np
from math import pi, sqrt
from lib import R, rot, hull_disc, rect

FAULT = len(sys.argv) > 1 and sys.argv[1] == 'fault'
seg = np.array([[-.25, 0.], [.25, 0.]]); K = rect(0.17 if FAULT else 0.1727)
step = 4e-5; th = np.arange(0, pi / 2 + step, step)
g = np.array([hull_disc(np.concatenate([seg, rot(K, t)])) for t in th]); k = int(g.argmin())
e = 0.1851 * step / 2; low = g.min() - (pi / 2 * e + pi * e * e)                # perimeter(H) <= pi/2: H lies in a disc of radius 1/4
ok = abs(g.min() - 0.1004664) < 2e-7 and len(th) > 39000
print('%s  %d angles from 0 to 90 deg: least hull %.7f at %.2f deg (spike 0006 has 0.1004664); with the step allowed for %.7f' % ('ok  ' if ok else 'FAIL', len(th), g.min(), np.degrees(th[k]), low))
print('     so a convex cover with a centre has area at least %.5f, as far as floating point goes' % (np.floor(low * 1e5) / 1e5))
if FAULT:
    print('planted fault ' + ('caught' if not ok else 'NOT caught'))
sys.exit(0 if ok != FAULT else 1)

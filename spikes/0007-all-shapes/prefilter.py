"""How much of the angles do the bounds of ARGUMENT.md, sections 2 and 3, settle with no shifts at all?

  python3 prefilter.py [samples] [seed]

The five curves of the search for 0.1023: disc, segment, rectangles 0.1168 and 0.1777, square. Angles of the three polygons are
drawn at random, the segment lies along 0. For each draw the greatest of the weights is found:
  disc: integral of the greatest width over 4 pi;  segment: W(across)/4;  rectangle p by q: (p W(across p) + q W(across q))/2,
where W is the greatest width of the five. If it is over the target, no shifts at these angles give a smaller hull.
The integral is a mean over 1440 directions. Numbers only. Floating point."""
import sys
import numpy as np
from math import pi

n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000; rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
U = np.arange(1440) * pi / 1440
P = np.array([0.1168, 0.1777, 0.25]); Q = 0.5 - P            # side p lies along the angle th, side q across it


def W(u, th):
    """Greatest width at the directions u (any shape), for the angles th (3,)."""
    w = np.maximum(1 / pi, 0.5 * np.abs(np.cos(u)))
    for p, q, t in zip(P, Q, th):
        w = np.maximum(w, p * np.abs(np.cos(u - t)) + q * np.abs(np.sin(u - t)))
    return w


vals = np.zeros((n, 5))
for k in range(n):
    th = rng.uniform(0, pi, 3)
    vals[k, 0] = W(U, th).mean() / 4                           # disc: (1/4pi) * pi * mean
    vals[k, 1] = W(np.array([pi / 2]), th)[0] / 4              # segment: a quarter of the width across it
    for i in range(3):                                         # sides p have their normal at th + 90, sides q at th
        vals[k, 2 + i] = 0.5 * (P[i] * W(np.array([th[i] + pi / 2]), th)[0] + Q[i] * W(np.array([th[i]]), th)[0])
best = vals.max(1)
assert n == len(best)
print('%d random sets of angles; least of the greatest weight %.6f, median %.6f' % (n, best.min(), np.median(best)))
for target in (0.0963296, 0.0975, 0.1, 0.1004, 0.1023):
    print('  target %.4f: settled with no shifts in %5.1f %% of the draws (disc alone %5.1f %%)' % (target, 100 * (best > target).mean(), 100 * (vals[:, 0] > target).mean()))
print('  which weight is greatest: disc %d, segment %d, rectangle 0.1168 %d, rectangle 0.1777 %d, square %d' % tuple((vals.argmax(1) == i).sum() for i in range(5)))

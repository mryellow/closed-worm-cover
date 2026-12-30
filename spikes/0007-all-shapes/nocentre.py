"""Do curves without a centre raise the perimeter bound? Then shifts come back, and the perimeter of the hull is convex in them.

  python3 nocentre.py SET [starts] [seed]      SET is 0, 1 or 2

Least perimeter of the hull of the disc, the segment along 0 and
  0: the square    1: the square and the regular triangle    2: the square, the triangle and the regular pentagon
over the angle and shift of each, by Powell's method from random starts. The value printed is that over 4 pi. It is an upper
estimate of the least value: a start can stop early. Numbers only. Needs scipy. Floating point."""
import sys
import numpy as np
from math import pi, cos, sin
from scipy.optimize import minimize

M = 1440; PH = np.arange(M) * 2 * pi / M; UX = np.cos(PH); UY = np.sin(PH)


def reg(n):
    a = np.arange(n) * 2 * pi / n; R = (1 / n) / (2 * sin(pi / n)); return np.stack([R * np.cos(a), R * np.sin(a)], 1)


def supp(P, th, t):
    c, s = cos(th), sin(th); X = c * P[:, 0] - s * P[:, 1] + t[0]; Y = s * P[:, 0] + c * P[:, 1] + t[1]
    return (X[:, None] * UX[None, :] + Y[:, None] * UY[None, :]).max(0)


base = np.maximum(1 / (2 * pi), 0.25 * np.abs(UX))
sets = [[reg(4)], [reg(4), reg(3)], [reg(4), reg(3), reg(5)]]
curves = sets[int(sys.argv[1])]; starts = int(sys.argv[2]) if len(sys.argv) > 2 else 40; rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 1)


def per(x):
    h = base.copy()
    for i, P in enumerate(curves):
        h = np.maximum(h, supp(P, x[3 * i], x[3 * i + 1:3 * i + 3]))
    return h.mean() * 2 * pi


assert abs(base.mean() * 2 * pi / (4 * pi) - 0.0963296) < 1e-6       # the disc and the segment alone
best = min(minimize(per, np.concatenate([[rng.uniform(0, 2 * pi), *rng.normal(0, .02, 2)] for _ in curves]), method='Powell', options={'xtol': 1e-5, 'ftol': 1e-10}).fun for _ in range(starts))
print('%d curves besides the disc and the segment, %d starts: least perimeter over 4 pi found %.6f' % (len(curves), starts, best / (4 * pi)))

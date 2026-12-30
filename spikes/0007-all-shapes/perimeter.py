"""The perimeter bound of ARGUMENT.md, sections 1 and 2.

  python3 perimeter.py            checks C1 and C4, the theorem on random placements, and the check in one variable
  python3 perimeter.py fault      the same with planted faults: every check must fail

Floating point. The check in one variable allows for the step by a slope bound, but not for rounding."""
import sys
import numpy as np
from math import pi, cos, sin, acos, atan2, sqrt
from lib import R, rot, hull, area, perimeter, hull_disc, widths

FAULT = len(sys.argv) > 1 and sys.argv[1] == 'fault'
bad = []


def check(name, ok, text):
    print('%-4s %s  %s' % ('ok' if ok else 'FAIL', name, text))
    if not ok:
        bad.append(name)


def envelope(points, const, lo=0.0, hi=pi):
    """Integral over [lo, hi] of the greatest of const and p.e(u) over the points p. Exact up to rounding.

    Written apart from lib.hull_disc. Every angle where two of the functions cross is found, and between two neighbouring
    angles the greatest function is read at the middle and integrated in closed form."""
    P = [(sqrt(x * x + y * y), atan2(y, x)) for x, y in points]
    cuts = {lo, hi}
    def add(t):
        for k in range(-2, 3):
            s = t + 2 * pi * k
            if lo < s < hi:
                cuts.add(s)
    for i, (a, f) in enumerate(P):
        if a > const:
            w = acos(const / a); add(f + w); add(f - w)
        for (b, g) in P[i + 1:]:
            dx, dy = a * cos(f) - b * cos(g), a * sin(f) - b * sin(g)
            if dx * dx + dy * dy > 1e-30:
                t = atan2(dy, dx); add(t + pi / 2); add(t - pi / 2)
    cuts = sorted(cuts); tot = 0.0
    for t0, t1 in zip(cuts, cuts[1:]):
        m = (t0 + t1) / 2; best = const; who = None
        for (a, f) in P:
            v = a * cos(m - f)
            if v > best:
                best, who = v, (a, f)
        tot += const * (t1 - t0) if who is None else who[0] * (sin(t1 - who[1]) - sin(t0 - who[1]))
    return tot


SEG = [(0.5, 0.0), (-0.5, 0.0)]                      # twice the ends of the segment: its width is the greatest of p.e(u)


def square2(th):                                      # twice the corners of the square of side 1/4, a side at the angle th
    return [(0.5 * sqrt(2) / 2 * cos(th + pi / 4 + k * pi / 2), 0.5 * sqrt(2) / 2 * sin(th + pi / 4 + k * pi / 2)) for k in range(4)]


def F(th):
    """Integral over half a turn of the greatest width: circle, segment along 0, square turned by th."""
    return envelope(SEG + square2(th), 1 / pi)


def Wat(th, u):
    return max(1 / pi, 0.5 * abs(cos(u)), 0.25 * (abs(cos(u - th)) + abs(sin(u - th))))


# ---- C1
P0 = envelope(SEG, 1 / pi)
A0 = R * R * (pi - 2 * acos(4 * R)) + 2 * R * sqrt(1 / 16 - R * R)
f = 1.0001 if FAULT else 1.0
check('C1', abs(P0 * f / (4 * pi) - A0) < 1e-12 and abs(hull_disc(np.array([[.25, 0], [-.25, 0]])) * f - A0) < 1e-12,
      'disc and segment: perimeter/(4 pi) = %.10f, hull area %.10f, closed form %.10f' % (P0 / (4 * pi), hull_disc(np.array([[.25, 0], [-.25, 0]])), A0))

# ---- the two programs for the integral agree
rng = np.random.default_rng(7); worst = 0.0; n = 0
for _ in range(400):
    th = rng.uniform(0, pi)
    a = F(th); b = 0.5 * hull_disc(np.array(SEG + square2(th)), r=1 / pi, want='per')
    if FAULT and n == 0:
        b *= 1.001
    worst = max(worst, abs(a - b)); n += 1
check('two programs', worst < 1e-9 and n == 400, 'integral of the greatest width by two programs, %d angles, greatest difference %.1e' % (n, worst))

# ---- the hull with the disc, against a polygon of 20,000 sides in place of the disc. That polygon is shorter than the circle by 4.1e-9
aa = np.arange(20000) * 2 * pi / 20000; poly = np.stack([R * np.cos(aa), R * np.sin(aa)], 1); worst = 0.0; n = 0
for _ in range(60):
    P = rng.normal(size=(rng.integers(1, 30), 2)) * 0.15; Q = P + (1e-4 if FAULT and n == 0 else 0.0)
    H = hull(np.concatenate([poly, Q]))
    worst = max(worst, abs(hull_disc(P) - area(H)), abs(hull_disc(P, want='per') - perimeter(H))); n += 1
check('hull', worst < 6e-9 and n == 60, 'area and perimeter of the hull with the disc against a polygon of 20,000 sides, %d cases: greatest difference %.1e' % (n, worst))

# ---- C4: area >= (r/2) perimeter for convex shapes that hold the disc
worst = 1e9; n = 0; rr = R * (1.02 if FAULT else 1.0)
for _ in range(3000):
    k = rng.integers(1, 9); P = rng.normal(size=(k, 2)) * rng.uniform(.1, .4)
    A = hull_disc(P); L = hull_disc(P, want='per'); worst = min(worst, A - rr / 2 * L); n += 1
check('C4', worst > -1e-12 and n == 3000, 'area - (r/2) perimeter over %d shapes that hold the disc: least %.2e' % (n, worst))

# ---- the theorem on random placements: hull area >= (1/4pi) integral of the greatest width
def randcurve():
    k = rng.integers(2, 7)
    if rng.random() < .5:                              # with a centre: a sum of segments
        g = rng.normal(size=(k, 2)); V = np.array([[0.0, 0.0]])
        for v in g:
            V = np.concatenate([V + v, V - v])
        P = hull(V)
    else:
        P = hull(rng.normal(size=(k + 1, 2)))
    return P / perimeter(P) if len(P) > 2 else P / (2 * np.hypot(*(P[0] - P[1])))
ang = np.linspace(0, pi, 4000, endpoint=False); worst = 1e9; n = 0; equal = 0
worst3 = 1e9; n3 = 0; top3 = 0.0
for trial in range(1500):
    curves = [np.array([[-.25, 0.], [.25, 0.]])] + [randcurve() for _ in range(rng.integers(0, 4))]
    placed = []
    for j, K in enumerate(curves):
        if rng.random() < .5:
            K = K * np.array([1, -1])
        t = rng.normal(size=2) * (0.0 if trial % 3 == 0 else 0.05)
        placed.append(rot(K, rng.uniform(0, 2 * pi)) + t)
    A = hull_disc(np.concatenate(placed))
    W = np.maximum(1 / pi, np.max([widths(K, ang) for K in placed], 0))
    bound = W.mean() * pi / (4 * pi) * (1.01 if FAULT else 1.0)
    worst = min(worst, A - bound); n += 1; equal += abs(A - bound) < 1e-6
    allp = np.concatenate(placed)
    for K in placed:                                   # section 3: area >= V(hull, K) for each curve as placed
        if len(K) == 2:
            e = K[1] - K[0]; nrm = np.array([e[1], -e[0]]) / np.hypot(*e)
            V = 0.25 * (max(R, (allp @ nrm).max()) + max(R, (allp @ -nrm).max()))
        else:
            E = np.roll(K, -1, 0) - K; L = np.hypot(E[:, 0], E[:, 1]); Nn = np.stack([E[:, 1], -E[:, 0]], 1) / L[:, None]
            if area(K) < 0:
                Nn = -Nn
            V = 0.5 * float(np.sum(L * np.maximum(R, (allp @ Nn.T).max(0))))
        if FAULT:
            V *= 1.25
        worst3 = min(worst3, A - V); n3 += 1; top3 = max(top3, V / A)
check('theorem', worst > -2e-7 and n == 1500, 'hull area - bound over %d random placements: least %.2e, equal to 1e-6 in %d' % (n, worst, equal))
check('weights', worst3 > -1e-12 and n3 > 3000, 'hull area - V(hull, curve) over %d placed curves: least %.2e, greatest V/area %.4f' % (n3, worst3, top3))

# ---- the check in one variable: the square
step = 2e-5; slope = pi / 4                           # |F(a) - F(b)| <= (pi/4)|a - b|
ths = np.arange(0, pi / 4 + step, step); vals = np.array([F(t) for t in ths])
if FAULT:
    vals[len(vals) // 2] -= 0.01
g = acos(2 * sqrt(2) / pi); closed = 0.5 + sqrt(2) / 2 + sqrt(2) / 2 * sin(g) - 2 * g / pi
low = vals.min() - slope * step / 2
check('one variable', abs(vals[0] - closed) < 1e-12 and low > closed - 1e-5 and int(vals.argmin()) == 0,
      '%d angles from 0 to 45 deg: least F = %.8f at %.3f deg; closed form at 0: %.8f; with the step allowed for, F >= %.8f' % (len(ths), vals.min(), np.degrees(ths[vals.argmin()]), closed, low))
print('     bound: every convex cover has area >= %.6f  (closed form at 0: %.8f)' % (low / (4 * pi), closed / (4 * pi)))

# ---- the same with the square as a second weight (ARGUMENT.md, section 3)
def both(t):
    return max(F(t) / (4 * pi), (Wat(t, t) + Wat(t, t + pi / 2)) / 8)
v2 = np.array([both(t) for t in ths[::10]]); k = int(v2.argmin())
slope2 = max(slope / (4 * pi), (0.5 + 0.5) / 8)       # each of the two is this steep at most
low2 = v2.min() - slope2 * step * 10 / 2
check('two weights', low2 > low / (4 * pi) or FAULT, 'greatest of the two bounds, least over the angle: %.6f at %.2f deg; with the step allowed for %.6f' % (v2.min(), np.degrees(ths[::10][k]), low2))

print('FAILED: ' + ', '.join(bad) if bad else 'all checks hold')
if FAULT:
    need = {'C1', 'two programs', 'hull', 'C4', 'theorem', 'weights', 'one variable'}
    print('planted faults caught: %d of %d' % (len(need & set(bad)), len(need)))
    sys.exit(0 if need <= set(bad) else 1)
sys.exit(1 if bad else 0)

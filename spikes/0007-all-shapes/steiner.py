"""The Steiner bound of ARGUMENT.md, section 5, and why it gives nothing.

  python3 steiner.py            checks C2 and C3, then the least hull of the disc, the segment and the image of one curve
  python3 steiner.py fault      planted faults: C2 and C3 must fail

Floating point."""
import sys
import numpy as np
from math import pi, sqrt, acos
from lib import R, rot, hull, area, perimeter, hull_disc, steiner_x, image, rect

FAULT = len(sys.argv) > 1 and sys.argv[1] == 'fault'
rng = np.random.default_rng(3); bad = []


def check(name, ok, text):
    print('%-4s %s  %s' % ('ok' if ok else 'FAIL', name, text))
    if not ok:
        bad.append(name)


def inside(P, Q, tol=1e-9):
    """Is every corner of P in the convex polygon Q (anticlockwise)?"""
    E = np.roll(Q, -1, 0) - Q
    for p in P:
        if np.any(E[:, 0] * (p[1] - Q[:, 1]) - E[:, 1] * (p[0] - Q[:, 0]) < -tol):
            return False
    return True


def randpoly(k, sym):
    if sym:
        V = np.array([[0.0, 0.0]])
        for v in rng.normal(size=(k, 2)):
            V = np.concatenate([V + v, V - v])
        P = hull(V)
    else:
        P = hull(rng.normal(size=(k + 2, 2)))
    return P / perimeter(P)


# ---- C2: the image keeps the area, and the image of a part lies in the image of the whole
dA = 0.0; n = 0; parts = 0
for _ in range(1500):
    B = hull(rng.normal(size=(rng.integers(4, 12), 2)))
    lam = rng.dirichlet(np.ones(len(B)), size=rng.integers(3, 7)); A = hull(lam @ B)      # a polygon inside B
    IA, IB = image(A), image(B)
    if FAULT:
        IA = image(rot(A, 0.3))                        # the image of a turned copy: no longer a part
    dA = max(dA, abs(area(IB) - area(B)), abs(area(image(A)) - area(A))); n += 1; parts += inside(IA, IB)
check('C2', dA < 1e-12 and parts == n == 1500, '%d pairs: areas kept to %.1e, image of the part inside the image of the whole in %d' % (n, dA, parts))

# ---- the image does not depend on the shift
d = 0.0
for _ in range(300):
    K = rot(randpoly(3, rng.random() < .5), rng.uniform(0, 6)); t = rng.normal(size=2)
    a, b = image(K), image(K + t)
    d = max(d, abs(area(a) - area(b)), abs(hull_disc(a) - hull_disc(b)))
check('shift', d < 1e-12, '300 curves: the image of a shifted curve is the same, to %.1e' % d)

# ---- the image of a curve lies in the image of its mean with its half turn, (K - K)/2
n = 0; parts = 0
for _ in range(600):
    K = rot(randpoly(rng.integers(2, 5), False), rng.uniform(0, 6)); Ks = hull(np.array([(p - q) / 2 for p in K for q in K]))
    if FAULT:
        Ks = 0.9 * Ks
    n += 1; parts += inside(image(K), image(Ks), 1e-9)
check('centre', parts == n == 600, '%d curves with no centre: the image lies in the image of (K - K)/2 in %d' % (n, parts))

# ---- C3: the hull of the images is never larger than the hull of the curves as placed
worst = 1e9; n = 0
seg = np.array([[-.25, 0.], [.25, 0.]])
for trial in range(800):
    al = rng.uniform(0, pi)                             # the line of the images is turned by al
    placed = [rot(seg, rng.uniform(0, pi)) + rng.normal(size=2) * .05]
    for _ in range(rng.integers(1, 4)):
        placed.append(rot(randpoly(rng.integers(2, 5), rng.random() < .6), rng.uniform(0, 2 * pi)) + rng.normal(size=2) * .05)
    A = hull_disc(np.concatenate(placed))
    im = [image(rot(K, -al)) for K in placed]
    if FAULT:
        im = [1.15 * K for K in im]
    B = hull_disc(np.concatenate(im)); worst = min(worst, A - B); n += 1
check('C3', worst > -1e-9 and n == 800, 'hull as placed - hull of the images over %d random placements: least %.2e' % (n, worst))

# ---- the bound with the line along the segment: least over the angle of the third curve
A0 = R * R * (pi - 2 * acos(4 * R)) + 2 * R * sqrt(1 / 16 - R * R)
th = np.linspace(0, pi, 361)
def reg(k):
    a = np.arange(k) * 2 * pi / k; P = np.stack([np.cos(a), np.sin(a)], 1); return P / perimeter(P)
named = [('rectangle %.4f' % a, rect(a)) for a in (0.05, 0.1168, 0.1727, 0.1777, 0.2, 0.225)] + [('square', rect(0.25)), ('triangle', reg(3)), ('hexagon', reg(6)), ('octagon', reg(8))]
named += [('random with a centre %d' % i, randpoly(rng.integers(2, 5), True)) for i in range(20)] + [('random %d' % i, randpoly(rng.integers(2, 5), False)) for i in range(20)]
gain = []
for name, K in named:
    g = np.array([hull_disc(np.concatenate([seg, image(rot(K, t))])) for t in th]); k = int(g.argmin())
    gain.append(g[k] - A0)
    if not name.startswith('random'):
        print('     %-18s least hull %.7f at %5.1f deg   (greatest %.6f)' % (name, g[k], np.degrees(th[k]), g.max()))
print('     50 curves in all: the least hull is over 0.0963296 by at most %.1e; %d of them gain more than 1e-7' % (max(gain), sum(x > 1e-7 for x in gain)))
# ---- the line at any angle: for each angle of the curve the best line is taken, then the worst angle of the curve
if not FAULT:
    step = 1.0; rel = np.radians(np.arange(0, 180, step)); m = len(rel)
    for name, K in [('square', rect(0.25)), ('rectangle 0.2000', rect(0.2)), ('rectangle 0.1727', rect(0.1727))]:
        im = [image(rot(K, a)) for a in rel]; best = (9, 0, 0)
        for it in range(m):
            top = (0, 0)
            for ip, p in enumerate(rel):                    # the segment's image lies along the line and is |cos p|/2 long
                k = (it - ip) % m; L1 = 0.25 * abs(np.cos(p))
                top = max(top, (hull_disc(np.concatenate([[[-L1, 0], [L1, 0]], im[k]])), ip))
            best = min(best, (top[0], it, top[1]))
        print('     line free, %-17s least over the curve of the greatest over the line: %.6f (curve at %.0f deg, line at %.0f deg), on a grid of %.0f deg' % (name, best[0], best[1] * step, best[2] * step, step))

print('FAILED: ' + ', '.join(bad) if bad else 'all checks hold')
if FAULT:
    need = {'C2', 'centre', 'C3'}
    print('planted faults caught: %d of %d' % (len(need & set(bad)), len(need)))
    sys.exit(0 if need <= set(bad) else 1)
sys.exit(1 if bad else 0)


"""The balance law of ARGUMENT.md, section 6, tried on the tightest arrangement of spike 0006.

  python3 balance.py CURVES PLACES            what is left over of the law, for several meanings of "touches"
  python3 balance.py CURVES PLACES fault      curve 7 is moved by 0.002 first: the law must fail
  python3 balance.py self                     the disc and the segment: balanced with one centre, not balanced when shifted

The outline presses on itself with force 1 for each unit of length. Each side's load is carried by the corners that touch that side.
At a least hull there is a way to share each side's load among them, with the same sum and the same moment as an even load, such
that on every curve the loads add to 0 and have no torque. The program looks for such a sharing by a linear program and prints
what is left over: the least sum over the curves of |sum of loads| + |torque|/0.1. Needs scipy. Floating point."""
import sys
import numpy as np
from math import pi, cos, sin
from scipy.optimize import linprog
from lib import hull, area, perimeter, outline, R


def put(K, ang, sh, fl):
    return [np.stack([sh[j, 0] + cos(ang[j]) * k[:, 0] - sin(ang[j]) * fl[j] * k[:, 1], sh[j, 1] + sin(ang[j]) * k[:, 0] + cos(ang[j]) * fl[j] * k[:, 1]], 1) for j, k in enumerate(K)]


def left_over(Z, sh, tol):
    """Returns the left over, the number of sides, of touching corners and of curves that touch."""
    n = len(Z); H = outline(hull(np.concatenate(Z)), tol); m = len(H)        # sides that are straight to within tol are one side
    E = np.roll(H, -1, 0) - H; L = np.hypot(E[:, 0], E[:, 1]); T = E / L[:, None]; Nn = np.stack([T[:, 1], -T[:, 0]], 1)
    var = []                                             # (side, curve, point, place along the side)
    for e in range(m):
        for j, z in enumerate(Z):
            d = (H[e] - z) @ Nn[e]; s = (z - H[e]) @ T[e]
            for q in np.nonzero((d < tol) & (s > -tol) & (s < L[e] + tol))[0]:
                var.append((e, j, z[q], min(max(s[q], 0.0), L[e])))
    nv = len(var); rows = []; rhs = []
    for e in range(m):                                   # same sum and same moment as an even load on the side
        a = np.zeros(nv + 6 * n); b = np.zeros(nv + 6 * n)
        for v, (ee, j, p, s) in enumerate(var):
            if ee == e:
                a[v] = 1; b[v] = s
        rows += [a, b]; rhs += [L[e], L[e] ** 2 / 2]
    for j in range(n):                                   # on each curve: sum of loads = u - u', torque = w - w'
        ax = np.zeros(nv + 6 * n); ay = np.zeros(nv + 6 * n); at = np.zeros(nv + 6 * n)
        for v, (e, jj, p, s) in enumerate(var):
            if jj == j:
                ax[v] = Nn[e, 0]; ay[v] = Nn[e, 1]; r = p - sh[j]; at[v] = (r[0] * Nn[e, 1] - r[1] * Nn[e, 0]) / 0.1
        for c, a in enumerate((ax, ay, at)):
            a[nv + 6 * j + 2 * c] = -1; a[nv + 6 * j + 2 * c + 1] = 1
        rows += [ax, ay, at]; rhs += [0, 0, 0]
    cost = np.concatenate([np.zeros(nv), np.ones(6 * n)])
    res = linprog(cost, A_eq=np.array(rows), b_eq=np.array(rhs), bounds=[(0, None)] * (nv + 6 * n), method='highs')
    return (res.fun if res.status == 0 else float('nan')), m, nv, len(set(v[1] for v in var))


if sys.argv[1] == 'self':
    a = np.arange(720) * 2 * pi / 720; K = [np.array([[-.25, 0.], [.25, 0.]]), np.stack([R * np.cos(a), R * np.sin(a)], 1)]
    out = []
    for shift in (0.0, 0.01):
        sh = np.array([[shift, 0.3 * shift], [0., 0.]]); Z = put(K, [0.0, 0.0], sh, [1, 1]); r = left_over(Z, sh, 1e-9)[0]; out.append(r)
        print('disc and segment, segment shifted by %.3f: area %.7f, left over %.2e' % (shift, area(hull(np.concatenate(Z))), r))
    ok = out[0] < 1e-9 and out[1] > 1e-3; print('self test ' + ('holds' if ok else 'FAILS')); sys.exit(0 if ok else 1)

t = open(sys.argv[1]).read().split(); n = int(t[0]); i = 1; K = []
for _ in range(n):
    m = int(t[i]); i += 3; K.append(np.array([(float(t[i + 2 * j]), float(t[i + 2 * j + 1])) for j in range(m)])); i += 2 * m
pl = [l.split() for l in open(sys.argv[2])]
assert len(pl) == n and i == len(t)
ang = np.array([float(p[0]) for p in pl]); sh = np.array([[float(p[1]), float(p[2])] for p in pl]); fl = np.array([-1.0 if p[3] == '1' else 1.0 for p in pl])
FAULT = len(sys.argv) > 3 and sys.argv[3] == 'fault'
if FAULT:
    sh[7] += np.array([0.002, 0.0])
Z = put(K, ang, sh, fl); H = hull(np.concatenate(Z)); m = len(H)
print('area %.7f, outline %.4f long with %d corners' % (area(H), perimeter(H), m))
print('touches within   sides  touching corners  curves   left over (0 means the law holds)')
out = []
for tol in (1e-12, 1e-9, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4):
    r, ms, nv, nc = left_over(Z, sh, tol); out.append(r)
    print('   %.0e      %7d %12d %10d   %.2e' % (tol, ms, nv, nc, r))
# the plain slope of the area: each side shared half and half between its two ends
F = np.zeros((n, 2)); own = {}
for j, z in enumerate(Z):
    for p in np.round(z, 15):
        own.setdefault(tuple(p), []).append(j)
for q in range(m):
    d = H[(q + 1) % m] - H[q - 1]; f = 0.5 * np.array([d[1], -d[0]]); o = own[tuple(np.round(H[q], 15))]
    for j in o:
        F[j] += f / len(o)
print('with each side of the hull shared half and half between its two ends: the sums of loads add to %.2e' % np.hypot(F[:, 0], F[:, 1]).sum())
if FAULT:
    ok = min(out[2:5]) > 1e-3
    print('planted fault %s: least left over from 1e-8 to 1e-6 is %.2e' % ('caught' if ok else 'NOT caught', min(out[2:5]))); sys.exit(0 if ok else 1)

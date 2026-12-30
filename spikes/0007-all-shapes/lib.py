"""Shared tools: hulls with the disc, Steiner images, widths. Floating point throughout."""
import numpy as np
from math import pi, cos, sin, acos, atan2, sqrt

R = 1 / (2 * pi)          # radius of the circle of length 1


def rot(P, a):
    c, s = cos(a), sin(a)
    P = np.asarray(P, float)
    return np.stack([c * P[:, 0] - s * P[:, 1], s * P[:, 0] + c * P[:, 1]], 1)


def hull(P):
    """Convex hull, anticlockwise, by the monotone chain."""
    P = sorted(set(map(tuple, np.round(np.asarray(P, float), 15))))
    if len(P) < 3:
        return np.array(P)
    def half(Q):
        h = []
        for p in Q:
            while len(h) > 1 and (h[-1][0] - h[-2][0]) * (p[1] - h[-2][1]) - (h[-1][1] - h[-2][1]) * (p[0] - h[-2][0]) <= 0:
                h.pop()
            h.append(p)
        return h
    lo, up = half(P), half(P[::-1])
    return np.array(lo[:-1] + up[:-1])


def area(P):
    P = np.asarray(P, float)
    if len(P) < 3:
        return 0.0
    x, y = P[:, 0], P[:, 1]
    return 0.5 * float(np.sum(x * np.roll(y, -1) - y * np.roll(x, -1)))


def perimeter(P):
    P = np.asarray(P, float)
    return float(np.sum(np.hypot(*(P - np.roll(P, -1, 0)).T)))


def hull_disc(P, r=R, want='area'):
    """Area (or perimeter) of the hull of the disc of radius r about 0 and the points P. Exact up to rounding.

    The support function h is the greatest of r and p.u. Every angle where two of these cross is found. Between two neighbouring
    angles the greatest one is read at the middle, and the stretch is integrated in closed form: area = half the integral of
    h^2 - h'^2, perimeter = the integral of h."""
    P = np.asarray(P, float).reshape(-1, 2)
    d = np.hypot(P[:, 0], P[:, 1])
    P = P[d > r]
    if len(P) == 0:
        return pi * r * r if want == 'area' else 2 * pi * r
    i, j = np.triu_indices(len(P), 1)                     # crossings of every pair
    if len(P) > 6:
        Q = hull(P)
        if len(Q) > 2:                                    # corners of a hull in order: only neighbours cross on top
            P = Q; i = np.arange(len(P)); j = (i + 1) % len(P)
    d = np.hypot(P[:, 0], P[:, 1]); psi = np.arctan2(P[:, 1], P[:, 0])
    w = np.arccos(np.minimum(1.0, r / d)); cuts = [psi + w, psi - w]
    if len(i):
        e = P[i] - P[j]; ok = np.hypot(e[:, 0], e[:, 1]) > 1e-15; t = np.arctan2(e[ok, 1], e[ok, 0])
        cuts += [t + pi / 2, t - pi / 2]
    c = np.unique(np.mod(np.concatenate(cuts), 2 * pi)); c = np.concatenate([c, [c[0] + 2 * pi]])
    mid = (c[:-1] + c[1:]) / 2; V = P @ np.stack([np.cos(mid), np.sin(mid)], 0)
    lab = V.argmax(0); top = V.max(0) > r; t0, t1 = c[:-1], c[1:]; dl = d[lab]; pl = psi[lab]
    if want == 'area':
        part = np.where(top, 0.25 * dl ** 2 * (np.sin(2 * (t1 - pl)) - np.sin(2 * (t0 - pl))), 0.5 * r * r * (t1 - t0))
    else:
        part = np.where(top, dl * (np.sin(t1 - pl) - np.sin(t0 - pl)), r * (t1 - t0))
    return float(part.sum())


def chords(P, xs):
    """Length of the vertical chord of the convex polygon P at each x of xs."""
    P = np.asarray(P, float); Q = np.roll(P, -1, 0)
    lo = np.full(len(xs), np.inf); hi = np.full(len(xs), -np.inf)
    for (x0, y0), (x1, y1) in zip(P, Q):
        a, b = min(x0, x1), max(x0, x1)
        m = (xs >= a - 1e-15) & (xs <= b + 1e-15)
        if not m.any():
            continue
        if b - a < 1e-15:
            ylo, yhi = min(y0, y1), max(y0, y1)
            lo[m] = np.minimum(lo[m], ylo); hi[m] = np.maximum(hi[m], yhi)
        else:
            y = y0 + (xs[m] - x0) * (y1 - y0) / (x1 - x0)
            lo[m] = np.minimum(lo[m], y); hi[m] = np.maximum(hi[m], y)
    c = hi - lo
    c[~np.isfinite(c)] = 0.0
    return np.maximum(c, 0.0)


def steiner_x(P):
    """Steiner image about the x axis: each vertical chord is slid until its middle is on the axis."""
    P = np.asarray(P, float)
    if len(P) == 2:                                   # a segment
        if abs(P[0, 0] - P[1, 0]) < 1e-15:
            L = abs(P[0, 1] - P[1, 1]); return np.array([[P[0, 0], -L / 2], [P[0, 0], L / 2]])
        return np.array([[P[0, 0], 0.0], [P[1, 0], 0.0]])
    xs = np.unique(P[:, 0]); c = chords(P, xs)
    up = np.stack([xs, c / 2], 1); dn = np.stack([xs, -c / 2], 1)
    return hull(np.concatenate([up, dn]))


def steiner_y(P):
    P = np.asarray(P, float)
    Q = steiner_x(P[:, ::-1])[:, ::-1]
    return Q[::-1] if len(Q) > 2 else Q            # anticlockwise again


def image(P):
    """The image used in the bound: about the x axis, then about the y axis. It does not depend on where P was."""
    return steiner_y(steiner_x(P))


def rect(a):
    """Rectangle of perimeter 1 with sides a and 1/2 - a, the side a along x."""
    b = 0.5 - a
    return np.array([[-a / 2, -b / 2], [a / 2, -b / 2], [a / 2, b / 2], [-a / 2, b / 2]])


def widths(P, ang):
    """Width of P across each direction of ang."""
    P = np.asarray(P, float); V = P @ np.stack([np.cos(ang), np.sin(ang)], 0)
    return V.max(0) - V.min(0)


def outline(H, tol):
    """The corners of the hull H that are left when runs of corners within tol of one straight line are joined into one side.

    Several curves can touch one straight side of the outline. Rounding then makes each touching corner a corner of the hull, with
    a turn of almost nothing. A side runs from a kept corner as far as every corner passed stays within tol of its line."""
    H = np.asarray(H, float); m = len(H)
    E = np.roll(H, -1, 0) - H; a = np.arctan2(E[:, 1], E[:, 0]); turn = (a - np.roll(a, 1) + pi) % (2 * pi) - pi
    start = int(np.argmax(turn)); keep = [start]; i = start
    while True:
        k = i + 1
        while k + 1 <= start + m:
            p, q = H[i % m], H[(k + 1) % m]; d = q - p; L = np.hypot(*d)
            mid = H[[(j % m) for j in range(i + 1, k + 1)]] - p
            if L < 1e-300 or np.abs(mid[:, 0] * d[1] - mid[:, 1] * d[0]).max() / L > tol:
                break
            k += 1
        if k >= start + m:
            break
        keep.append(k % m); i = k
    return H[keep]

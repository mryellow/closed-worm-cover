"""How far can the perimeter bound go? A loop between arrangements and curves, in widths alone.

  python3 game.py N ROUNDS SEED SECONDS       N directions in half a turn; 180 or 360

A curve with a centre is a width function on N directions. A placement is a turn by whole steps, or a flip. Each round finds the
turns with the least integral of the greatest width, then looks for a curve of length 1 whose width fits worst under that
greatest width W, by a chain of linear programs, and adds it.

  below = the least integral found, over 4 pi. Too high if a better set of turns was missed.
  above = below over the worst scale found. Too low if a worse curve was missed.

Both are estimates and neither is a bound. Needs scipy. Floating point."""
import sys, time
import numpy as np
from math import pi
from scipy.optimize import linprog

N = int(sys.argv[1]); rounds = int(sys.argv[2]); seed = int(sys.argv[3]); tmax = float(sys.argv[4])
U = np.arange(N) * pi / N
C = np.abs(np.cos(U[:, None] - U[None, :])) * 0.5      # width = C @ mu, mu a probability vector on the directions of the sides
rng = np.random.default_rng(seed)


def turns(w):
    return np.stack([np.roll(w, k) for k in range(N)] + [np.roll(w[::-1], k) for k in range(N)])


def arrange(Ws, starts, first=None):
    """Least mean of the greatest width: one curve at a time, from random starts, and from the turns of the round before.
    Curve 0, the segment, is not turned."""
    n = len(Ws); best = None; rot = [turns(w) for w in Ws]
    for s in range(starts + 1):
        ks = rng.integers(0, 2 * N, n); ks[0] = 0
        if s == 0 and first is not None:
            ks[:len(first)] = first
        cur = np.stack([rot[i][ks[i]] for i in range(n)])
        for sweep in range(50):
            ch = False
            for i in (np.arange(len(first), n) if s == 0 and sweep == 0 and first is not None else rng.permutation(np.arange(1, n))):
                v = np.maximum(rot[i], np.delete(cur, i, 0).max(0)[None, :]).mean(1); k = int(v.argmin())
                if v[k] < v[ks[i]] - 1e-13:
                    ks[i] = k; cur[i] = rot[i][k]; ch = True
            if not ch and sweep > 0:
                break
        val = cur.max(0).mean() * pi
        if best is None or val < best[0] - 1e-12:
            best = (val, cur.max(0), ks.copy())
    return best


def fit(w, W):
    """Largest scale at which some turn or flip of w lies under W."""
    return (W[None, :] / turns(w)).min(1).max()


def attack(W, mu, iters=40):
    last = None
    for it in range(iters):
        w = C @ mu; cons = []
        for flip in (0, 1):                               # for each turn, the direction where the curve sticks out most
            ww = w[::-1] if flip else w
            for k in range(N):
                u = int((np.roll(ww, k) / W).argmax()); idx = (u - k) % N
                cons.append(np.concatenate([-(C[idx] if not flip else C[(N - 1 - idx) % N]), [W[u]]]))
        c = np.zeros(N + 1); c[-1] = -1
        res = linprog(c, A_ub=np.array(cons), b_ub=np.zeros(len(cons)), A_eq=np.concatenate([np.ones(N), [0]])[None, :], b_eq=[1], bounds=[(0, None)] * (N + 1), method='highs')
        if res.status != 0:
            break
        mu = res.x[:N]; lam = fit(C @ mu, W)
        if last is not None and lam <= last + 1e-9:
            break
        last = lam
    return fit(C @ mu, W), mu


def randmu():
    k = rng.integers(2, 7); mu = np.zeros(N); mu[rng.integers(0, N, k)] = rng.uniform(.2, 1, k); return mu / mu.sum()


seg = 0.5 * np.abs(np.cos(U)); disc = np.full(N, 1 / pi); sq = C @ np.eye(N)[[0, N // 2]].mean(0)
assert abs(arrange([seg, disc], 1)[0] / (4 * pi) - 0.0963296) < 2e-6           # the disc and the segment alone
Ws = [seg, disc, sq]; t0 = time.time(); ks = None
for r in range(rounds):
    val, W, ks = arrange(Ws, 20 + 2 * len(Ws), ks)
    found = sorted((attack(W, randmu()) for _ in range(6)), key=lambda x: x[0])
    lam = min(1.0, found[0][0])
    print('round %2d  curves %2d  below %.6f  worst scale %.5f  above %.6f  %3.0f s' % (r, len(Ws), val / (4 * pi), lam, val / lam / (4 * pi), time.time() - t0), flush=True)
    Ws += [C @ mu for l, mu in found[:2] if l < 1 - 1e-6]
    if time.time() - t0 > tmax:
        break

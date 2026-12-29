"""The reference of K5. Reads lines `angle cos sin vx vy wx wy` in units of 2^-40, and tests with 70 digits that cos and sin are
within 1 unit (kappa), and that w is within 2 units (epsilon) of v turned by the angle. Exits with 1 if any is not."""
import sys
from decimal import Decimal, getcontext

getcontext().prec = 70
ONE = Decimal(2**40)


def series(x, first, k):
    total, term = Decimal(0), first
    while abs(term) > Decimal(10) ** -65:
        total += term
        term = -term * x * x / ((k + 1) * (k + 2))
        k += 2
    return total


def main():
    count, worst_kappa, worst_epsilon = 0, Decimal(0), Decimal(0)
    for line in sys.stdin:
        angle, cos, sin, vx, vy, wx, wy = (Decimal(word) for word in line.split())
        x = angle / ONE
        c, s = series(x, Decimal(1), 0), series(x, x, 1)
        assert abs(c * c + s * s - 1) < Decimal(10) ** -60
        worst_kappa = max(worst_kappa, abs(cos - c * ONE), abs(sin - s * ONE))
        off = ((wx - (c * vx - s * vy)) ** 2 + (wy - (c * vy + s * vx)) ** 2).sqrt()
        worst_epsilon = max(worst_epsilon, off)
        count += 1
    print(f"compared {count} angles, kappa at most {worst_kappa:.4f} units, epsilon at most {worst_epsilon:.4f} units")
    sys.exit(0 if count and worst_kappa <= 1 and worst_epsilon <= 2 else 1)


main()

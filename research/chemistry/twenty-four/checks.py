"""Rational bounds for the angles and the two caps used in the 24-bond test."""

from fractions import Fraction as F
from math import factorial

from grid import atan, check


def run():
    a, b = atan(5)
    c, d = atan(239)
    low, high = 16 * a - 4 * d, 16 * b - 4 * c

    def cos(deg, upper):
        x = (low if upper else high) * deg / 180
        return sum(
            (-1) ** j * x ** (2 * j) / factorial(2 * j) for j in range(11 if upper else 12)
        )

    L, H = F(4989, 10000), F(5011, 10000)
    R = F(1001, 1000)
    check(1 - (1 - (R - 1) ** 2) / (2 * R**2) < F(501, 1000))
    check(1 - R * R / 2 > L)
    # Angular separation and the upper bounds on angles of small faces.
    check((H - L * L) / (1 - L * L) < cos(70, False))
    check((L - H * H) / (1 - H * H) > cos(71, True))
    z = 4 * L * L / (1 + H) - 1
    check(z > F(-337, 1000))
    check((z - H * H) / (1 - H * H) > cos(142, True))
    check(F(1, 2) * (1 + z) > H**2)
    # Justify the bound on the common-neighbour count.
    check(2 - 2 * H > F(998, 1000) ** 2)
    check((H - L) / F(998, 1000) < F(3, 1000))
    check((H - L) / L < F(5, 1000))
    check(F(5**2 + 6**2 + 2 * (5 + 6) * 1000, 10**6) < 2 - 2 * H)
    # Any sixth point other than the marked one has height <-0.26
    # along that point. Its longitude is within 40 degrees of a ring site.
    f = F(26, 100)
    for y in (-f, H):
        x = L if y > 0 else H
        check((1 - y * y) * (1 - H * H) * cos(40, False) ** 2 > (H - x * y) ** 2)
    # A point at height <=-0.26 sees a possible bond to a ring site
    # only within a longitude difference smaller than 60 degrees.
    check((L + f * L) ** 2 > (1 - f * f) * (1 - L * L) / 4)
    h = lambda p: F(1024**2 - p**2, 1024**2 + p**2)
    check(h(1768) > -L and h(1776) < -F(501, 1000))
    check(h(792) < f and h(2240) == -F(969, 1481))
    print("Spherical inequality checks passed.")


if __name__ == "__main__":
    run()

"""Produce rigorous circular separation lower bounds at radial grid points."""

import sys
from bisect import bisect_left
from fractions import Fraction as Q
from math import factorial

T = 262144
S = 1024
U = 1 << 50


def check(cond):
    if not cond:
        raise ArithmeticError("grid check failed")


def atan(n):
    lo = sum(Q((-1) ** k, (2 * k + 1) * n ** (2 * k + 1)) for k in range(16))
    return lo, lo + Q(1, 33 * n**33)


def table():
    a, b = atan(5)
    c, d = atan(239)
    low, high = Q(31415926, 10**7), Q(31415927, 10**7)
    check(low < 16 * a - 4 * d < 16 * b - 4 * c < high)
    # Ordered pair of labels obtained by flooring the longitudes.
    # If their circular separation is k, the true angle is at most k+1 ticks.
    # Bound -cos from above by the Taylor sum through degree 22.
    num, den = 2 * high.numerator, T * high.denominator
    check((T // 2 - 1) * num < low * den)
    scale = factorial(22) * den**22
    terms = [(-1) ** j * (scale // (factorial(2 * j) * den ** (2 * j))) for j in range(12)]
    neg = []
    for k in range(T // 2 - 1):
        y = (num * (k + 1)) ** 2
        value = 0
        for z in reversed(terms):
            value = value * y + z
        neg.append(min(U, -(value * U // scale)))
    neg.extend([U, U])
    check(len(neg) == T // 2 + 1 and min(neg) >= -U and neg == sorted(neg))
    return neg


def generate(f):
    # All directions have pairwise inner products at most 501/1000.
    # The shorter grid at 1776 is a subset of the grid at 2240.
    neg = table()

    def gap(n, d):
        if n >= d:
            return 0
        if n < -d:
            return T // 2 + 1
        return bisect_left(neg, -(U * n // d))

    print(T, 2240, 4, file=f)
    for p in range(0, 2241, 4):
        l, h, z = S * S + p * p, S * S - p * p, 2 * S * p
        for q in range(0, p + 1, 4):
            m, j, w = S * S + q * q, S * S - q * q, 2 * S * q
            print(gap(501 * l * m - 1000 * h * j, 1000 * z * w), file=f)


if __name__ == "__main__":
    with open(sys.argv[1], "w") as f:
        generate(f)

"""Generate certified scalar Taylor polynomials using only integer arithmetic.

For d = 1, 2, 3 the function is the spherical average of cos(sqrt(x) u_1)
in dimension d. For d = 0 we use exp(-x). See the proof note.
"""

import sys
from fractions import Fraction as F
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

N = 10
Q = 1 << 39
SIZES = (64, 1024, 2048, 1280)


def den(d, n):
    return n if d == 0 else 2 * n * (2 * n + d - 2)


def factor(d, k):
    return prod(den(d, n) for n in range(1, k + 1))


def coeff(d, x, k):
    # x is the midpoint, an odd quarter in the exponential case.
    # Compute Phi_(d+2k)(x) via an alternating rational series, or exp(-x).
    D = d + 2 * k if d else 0
    num = pw = div = 1
    j = 0
    while True:
        j += 1
        m = den(D, j) * x.denominator
        pw *= -x.numerator
        div *= m
        num = num * m + pw
        # Subsequent denominators grow, hence the rest is smaller than this term.
        if abs(pw) << 80 <= div and x.numerator <= m:
            break
    h = F(4) if d else F(1, 4)
    b = (-h) ** k / factor(d, k)
    assert abs(b) <= 2
    return (num * b.numerator * Q) // (div * b.denominator)


def generate(path):
    with path.open("w") as file:
        print(Q, N, *SIZES, file=file)
        for d, size in enumerate(SIZES):
            h = F(4) if d else F(1, 4)
            # Bounds on both the Taylor and differentiated Taylor remainder
            # throughout the closed interval, in units of 1/Q.
            assert Q * h ** (N + 1) / factor(d, N + 1) < 1
            assert Q * (N + 1) * h**N / factor(d, N + 1) < 1
            for i in range(size):
                x = h * (2 * i + 1)
                print(*(coeff(d, x, k) for k in range(N + 1)), file=file)
            print("generated", size, "polynomials for dimension", d, flush=True)


if __name__ == "__main__":
    generate(Path(sys.argv[1]))

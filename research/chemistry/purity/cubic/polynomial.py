"""Exact polynomial inequalities for the first five even-gap levels.
Python 3.10 or later, standard library only, assertions enabled.
"""
from fractions import Fraction
from math import comb, factorial
from itertools import repeat
from collections import defaultdict
import sys

# A polynomial uses a dict of integer coefficients. Monomial X^x T^t S^s
# has key x + 128*t + 128^2*s. All products below have fewer than 128
# affine factors. Adding the keys therefore adds the exponents exactly.
BASE = 128
X = (0, 1, 0, 0)
T = (0, 0, 1, 0)
S = (0, 0, 0, 1)

def linear(*args):
    """Add constants and affine forms, in constant, X, T, S order."""
    return tuple(map(sum, zip(*((p, 0, 0, 0) if isinstance(p, int) else p
                                for p in args))))

def factors(z, n, step=-1):
    assert n >= 0
    return [linear(z, step*i) for i in range(n)]

def add_product(total, coefficient, forms):
    assert len(forms) < BASE
    poly = {0: coefficient}
    for f in forms:
        if not any(f):
            return
        tmp = defaultdict(int)
        for delta, val in zip((0, 1, BASE, BASE**2), f):
            if val:
                for key, c in poly.items():
                    tmp[key+delta] += val*c
        poly = tmp
    for key, val in poly.items():
        total[key] += val

def region(h, s0, t0):
    n = 2*h+1
    s = linear(s0, S if s0 == h+1 else 0)
    t = linear(t0, T if s0+t0 == h+1 else 0)
    d = linear(s, s)
    y = linear(X, d)
    k = linear(y, t)
    a0 = linear(t, s)  # the quantity A, independent of the complement a
    l = min(n, 2*s0-1)
    j = min(h+1, s0+t0)
    # Clear n! (y-1)_fall(l) A_fall(j). Both factors are strictly positive.
    actual = defaultdict(int)
    for m in range(l+1):
        c = n-m
        for alpha in range(m+1):
            beta = m-alpha
            p = linear(X, beta)
            q = linear(y, -alpha)
            for v in range(c+1):
                gamma = c-v
                shift = beta+gamma-h
                if shift > j:
                    # The factorial ratio has a negative top index, so r>k.
                    assert s0 <= h and s0+t0 < h+1 and gamma > t0+alpha
                    continue
                coeff = (-1)**(alpha+v)*comb(n, m)*comb(m, alpha)*comb(c, v)
                # The denominator y-alpha cancels from y (y-1)_fall(l).
                forms = [linear(y, -i) for i in range(l+1) if i != alpha]
                forms += factors(y, alpha)
                forms += factors(p, beta)
                forms += factors(q, gamma, 1)
                forms += factors(p, v)
                forms += factors(linear(t, d), beta)
                forms += factors(linear(t, alpha), gamma)
                forms += factors(linear(a0, -shift), j-shift)
                add_product(actual, coeff, forms)
    target = defaultdict(int)
    # k^(3h) times (1/(y-1) + s(2s-1)/A), with the same denominator cleared.
    common = list(repeat(k, 3*h))
    add_product(target, factorial(n), common
                + factors(linear(y, -2), l-1) + factors(a0, j))
    add_product(target, factorial(n), common
                + [s, linear(d, -1)] + factors(linear(y, -1), l)
                + factors(linear(a0, -1), j-1))
    assert target and min(target.values()) > 0
    worst = Fraction()
    for key, value in actual.items():
        if value:
            assert abs(value) <= target.get(key, 0), (h, s0, t0, key, value)
            worst = max(worst, Fraction(abs(value), target[key]))
    return worst

def check(h):
    results = []
    for s0 in range(1, h+2):
        for t0 in range(h+2-s0):
            result = region(h, s0, t0)
            results.append(result)
            print('PASS', h, s0, t0, result, flush=True)
    print('level', h, 'regions', len(results), 'largest ratio', max(results),
          flush=True)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    for h in (list(map(int, sys.argv[1:])) or range(1, 6)):
        check(h)

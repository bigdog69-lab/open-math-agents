"""Exact finite checks of the particle-hole purity identity.

Run with Python 3.10 or later, no dependencies. All arithmetic on coefficients
uses pairs of integers. Squared norms do not require square roots. These are
tests of the normalization and signs, not tests of asymptotic estimates.
"""
from collections import defaultdict
from itertools import combinations
from math import comb
from random import Random


def inversions(left, right):
    return sum(i > j for i in left for j in right)


def complement(x, d):
    # Product of a_i + a_i^*, in increasing order, applied from the right.
    # The factor at i sees as many occupied lower sites as in the original.
    ans = {}
    for I, (u, v) in x.items():
        J = tuple(i for i in range(d) if i not in I)
        sign = (-1)**sum(d - 1 - i for i in I)
        ans[J] = (sign*u, sign*v)
    return ans


def purity(x, k):
    # In the normalized determinant basis the trace-binomial marginal is
    # the Gram matrix of the contractions by the k-subsets.
    fl = defaultdict(list)
    for I, (re, im) in x.items():
        for A in combinations(I, k):
            B = tuple(i for i in I if i not in A)
            sign = (-1)**inversions(A, B)
            fl[B].append((A, sign*re, sign*im))
    gram = defaultdict(complex_pair)
    for col in fl.values():
        for A, x1, y1 in col:
            for B, x2, y2 in col:
                g = gram[A, B]
                g[0] += x1*x2 + y1*y2
                g[1] += y1*x2 - x1*y2
    return sum(u*u + v*v for u, v in gram.values())


def complex_pair():
    return [0, 0]


def verify(x, n, d):
    h = d-n
    assert 0 <= h <= n
    holes = complement(x, d)
    norm = sum(u*u+v*v for u, v in x.values())
    assert norm > 0
    A = [purity(x, j) for j in range(n+1)]
    B = [purity(holes, j) for j in range(h+1)]
    assert A == A[::-1] and B == B[::-1]
    assert A[0] == B[0] == norm**2
    assert n*norm**2-A[1] == h*norm**2-(B[1] if h else 0)
    for k in range(n+1):
        assert A[k] == sum(comb(n-h, k-j)*B[j] for j in range(min(k,h)+1))
    return len(A)


def main():
    rng = Random(123041)
    cases = cuts = 0
    for n in range(1, 10):
        for h in range(min(n, 12-n)+1):
            d = n+h
            ix = list(combinations(range(d), n))
            for length in sorted({1, min(len(ix), 5), min(len(ix), 26)}):
                x = {I: (rng.randrange(-9,10), rng.randrange(-9,10))
                     for I in rng.sample(ix, length)}
                cuts += verify(x, n, d)
                cases += 1
    # A relative imaginary phase between disjoint occupied pairs.
    for n in range(2, 11):
        x = {tuple(range(n)): (1, 0),
             tuple(range(n-2))+(n, n+1): (0, 1)}
        cuts += verify(x, n, n+2)
        cases += 1
    print(f"PASS. {cases} integer states, {cuts} cut identities.")


if __name__ == "__main__":
    main()

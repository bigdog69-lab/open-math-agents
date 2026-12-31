"""Interpolation for three-column tests and symmetry of the all-ordinary triple."""

from itertools import product
from basis import S, T, I, conj, nonneg, Poly
from fractions import Fraction as F


R = [0, 1, 8, 9, 10, 11, 12, 13]
A = [10, 11, 12, 13]


def piece(K):
    return [[sum((S[i][k] * T[k][j] for k in K), Poly()) for j in I] for i in I]


G = piece(A)
L = piece([conj(i) for i in A])
B = piece([i for i in I if i not in A and conj(i) not in A])
assert all(
    nonneg(B[i][j])
    and G[i][j] == G[j][i]
    and B[i][j] == B[j][i]
    and B[conj(i)][conj(j)] == B[i][j]
    and L[conj(i)][conj(j)] == G[i][j]
    and (not G[i][j] or i in R and j in R)
    for i, j in product(I, repeat=2)
)


def lagrange(points):
    # Return an integer numerator basis for interpolation at t=2-z-1/z
    # in the variable t=4s/(1+s) on the nonnegative half-line.
    values = []
    for a in points:
        f = [F(1)]
        for b in points:
            if a == b:
                continue
            f = [((4 - b) * x - b * y) / (a - b) for x, y in zip([F(0)] + f, f + [F(0)])]
        values.append(f)
    return values


N = 5
a = list(range(1, N + 1))
coeff = lagrange([F(2) - j - F(1, j) for j in a])

"""Exact tests for the two-column steps at and near a pair of equal turns.
Run with ordinary Python 3.10+ and python-flint. See basis.py for definitions.
"""

from itertools import product
from basis import T, rev, nonneg, Poly, u, I, conj, matvec


def local(w, v):
    # active mass w, middle u, spectator v.
    F = lambda a: [[a, 1], [1, 0]]
    A, B, C = F(w), F(u), F(v)
    t = [[Poly() for j in I] for i in I]
    for a, b, c, i, j, k in product((0, 1), repeat=6):
        t[4 * c + 2 * b + a][4 * i + 2 * j + k] = Poly(A[a][i] * B[b][j] * C[c][k])
    for i, j in product((0, 1), repeat=2):
        t[4 * i][j] += C[i][j]
    for h in [0, 6]:
        k, e, z, W = 8 + h, 10 + h, 12 + h, 13 + h
        for i, j in product((0, 1), repeat=2):
            for r, s in [(4 * i, k + j), (e + i, j), (e + i, k + j)]:
                t[r][s] = Poly(C[i][j])
            t[k + i][e + j] = Poly(A[i][j])
        t[k][z] = t[z][e] = t[z][W] = t[W][z] = Poly(1)
        t[z][z] = -u
    assert all(
        t[rev(i)][j] == t[rev(j)][i] and t[conj(i)][conj(j)] == t[i][j]
        for i, j in product(I, repeat=2)
    )
    return t


assert local(u, u) == T
U = local(u, 0)
Up = local(u + 1, 0)
K = [[Up[i][j] - U[i][j] for j in I] for i in I]
D = [0] * 4 + [2] * 4 + [1, 1, 0, 2, 1, 1] * 2
J = [rev(conj(i)) for i in I]
assert all(J[J[i]] == i and D[conj(i)] == D[i] for i in I)


def mix(a, b):
    return [[sum((a[rev(i)][k] * b[k][j] for k in I), Poly()) for j in I] for i in I]


assert all(nonneg(t) for row in mix(K, T) for t in row)
assert all(nonneg(t) for row in K for t in row)
assert all(not any(K[i]) or D[J[i]] == 0 for i in I)
M = mix(U, T)
A = [0, 1, 4, 8, 9, 10, 11, 12, 13]
B = [0, 1, 3, 8, 9, 10, 11, 12, 13]
assert all(
    nonneg(M[i][j]) or (i in B and j in A) or (conj(i) in B and conj(j) in A)
    for i, j in product(I, repeat=2)
)


def mid(p, q):
    a = [i for i in B if q[i]]
    b = [i for i in A if p[i]]
    H = [[Poly() for i in a + b] for j in a + b]
    for h, i in enumerate(a):
        for k, j in enumerate(b, len(a)):
            w = M[i][j] * (1 if max(i, j) < 8 else 2)
            H[h][h] += w * p[j]
            H[h][k] = -w * p[j]
            H[k][k] += w * q[i]
            H[k][h] = -w * q[i]
    return H


def seam(q):
    a = matvec(U, q)
    b = matvec(K, q)
    y = [a[J[i]] for i in I]
    Z = [b[J[i]] for i in I]
    assert all(nonneg(t) for t in y + Z)
    return [[y[i] if D[i] == k else Poly() for i in I] for k in range(3)] + [Z]


def add(a, b):
    return [x + y for x, y in zip(a, b)]


def cap(q):
    a, b, c, d = seam(q)
    assert not any(matvec(K, b)) and not any(matvec(K, c))
    return [
        matvec(U, a),
        matvec(U, add(a, b)),
        matvec(U, c),
        matvec(K, a),
        matvec(U, d),
        matvec(K, d),
    ]


def check(v):
    assert all(nonneg(t) for t in v)
    assert all(v[i] == v[conj(i)] for i in I)
    assert nonneg(v[10] - 2 * u * v[12])


def trim(v):
    return tuple(tuple(map(int, w)) for w in v)


# The term of exponent two in the seam vector is harmless for every
# two-column test. This also covers the refined distance-two inputs.
assert all(D[i] != 2 or all(nonneg(t) for t in M[i]) for i in I)

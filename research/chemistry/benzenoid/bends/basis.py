"""Exact checks for the bent benzenoid strip. Python 3.10+, python-flint.
All scalar entries used for the signs are integer polynomials.
"""

from flint import fmpz_poly as Poly
from itertools import product

if not __debug__:
    raise SystemExit("Assertions are required")
u = Poly([0, 1])
I = range(20)


def conj(i):
    return i if i < 8 else i + 6 if i < 14 else i - 6


def rev(i):
    return int(format(i, "03b")[::-1], 2) if i < 8 else i + [2, 2, -2, -2, 0, 0][(i - 8) % 6]


def transfer(spectator):
    # N[4a+2b+c], C0,C1,E0,E1,Z,W, and conjugates in the same order.
    T = [[Poly() for j in I] for i in I]
    D = [[u, 1], [1, 0]]
    F = [[spectator, 1], [1, 0]]
    for a, b, c, i, j, k in product((0, 1), repeat=6):
        T[4 * c + 2 * b + a][4 * i + 2 * j + k] = Poly(D[a][i] * D[b][j] * F[c][k])
    for i, j in product((0, 1), repeat=2):
        T[4 * i][j] += F[i][j]
    for t in [0, 6]:
        C, E, Z, W = 8 + t, 10 + t, 12 + t, 13 + t
        for i, j in product((0, 1), repeat=2):
            for r, s in [(4 * i, C + j), (E + i, j), (E + i, C + j)]:
                T[r][s] = Poly(F[i][j])
            T[C + i][E + j] = Poly(D[i][j])
        T[C][Z] = T[Z][E] = T[Z][W] = T[W][Z] = Poly(1)
        T[Z][Z] = -u
    assert all(T[rev(i)][j] == T[rev(j)][i] for i, j in product(I, repeat=2))
    assert all(T[conj(i)][conj(j)] == T[i][j] for i, j in product(I, repeat=2))
    return T


def matvec(T, x):
    return [sum((t * v for t, v in zip(row, x) if t and v), Poly()) for row in T]


def unit(i):
    return [Poly(int(j == i or conj(j) == i)) for j in I]


def nonneg(p):
    return all(t >= 0 for t in p)


T = transfer(u)
S = [[sum((T[rev(i)][k] * T[k][j] for k in I), Poly()) for j in I] for i in I]
assert S == list(map(list, zip(*S)))
R = [0, 1, 8, 9, 10, 11, 12, 13]
Rbar = [conj(i) for i in R]
for i, j in product(I, repeat=2):
    if not any(i in A and j in A for A in (R, Rbar)):
        assert nonneg(S[i][j])
    assert S[i][j] == S[conj(i)][conj(j)]


def reduced(p, q):
    U = [i for i in R if p[i]]
    V = [i for i in R if q[i]]
    # Divide each row of the symmetric Laplacian by the associated
    # strictly positive left or right coefficient polynomial.
    L = [[Poly() for _ in U + V] for _ in U + V]
    for a, i in enumerate(U):
        for b, j in enumerate(V, len(U)):
            w = S[i][j] * (1 if max(i, j) < 8 else 2)
            L[a][a] += w * q[j]
            L[b][b] += w * p[i]
            L[a][b] = -w * q[j]
            L[b][a] = -w * p[i]
    return L


def cap_rays():
    """Generators for the zero-phase end of the molecule after elimination."""
    b = [unit(i) for i in range(14)]

    def lin(*args):
        return [sum((c * v[j] for c, v in args), Poly()) for j in I]

    # A2 = 2 A.  The order of the auxiliary rays is A2,D,B,X,Y.
    A2 = lin((2, b[0]), (2 * u, b[1]), (1, b[3]), (2, b[10]))
    D = lin((2, b[0]), (u, b[1]), (1, b[10]))
    B = lin((u, b[8]), (1, b[9]), (1, b[12]), (u, A2))
    C = lin((1 + 2 * u * u, b[8]), (2 * u, b[9]), (u, b[12]), (1, b[13]), (2 * u * u, A2))
    X = lin((1, C), (u, b[1]))
    Y = lin((1, C), (2 * u, b[7]))
    return b[:10] + [b[11], A2, D, B, X, Y]


def pre_rays():
    """The four generators used when adding a column for parity."""
    b = [unit(i) for i in range(14)]

    def lin(*args):
        return [sum((c * v[j] for c, v in args), Poly()) for j in I]

    A = lin((1, b[10]), (2, b[0]))
    B = lin((1, b[10]), (2 * u, b[1]), (2, b[3]))
    return [A, B, lin((2 * u, A), (1, b[12])), lin((2 * u, B), (1, b[12]), (2, b[9]))]


def initial(p, q):
    # Keep targets R.  The three nonzero neutral input states have one phase.
    groups = [[0, 1, 3], [9], [10], [12]]
    n = len(groups)
    L = [[Poly() for _ in range(n + len(R))] for _ in range(n + len(R))]
    for a, g in enumerate(groups):
        for b, j in enumerate(R, n):
            w = sum((p[i] * S[i][j] * (1 if max(i, j) < 8 else 2) for i in g), Poly())
            L[a][a] += w * q[j]
            L[b][b] += w
            L[a][b] = -w * q[j]
            L[b][a] = -w
    return L

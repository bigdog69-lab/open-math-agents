"""An exact 38-facet example in No. 214. No floating-point arithmetic."""

from collections import Counter
from itertools import product, combinations
from fractions import Fraction as F
from math import gcd, lcm
from tables import mat, load
import sys


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def cross(x, y):
    return (x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0])


def meet(a, b, c):
    r, s, t = cross(b, c), cross(c, a), cross(a, b)
    d = dot(a, r)
    if not d:
        return
    u = tuple(i * dot(a, a) + j * dot(b, b) + k * dot(c, c) for i, j, k in zip(r, s, t)) + (d,)
    m = gcd(*u) * (1 if d > 0 else -1)
    return tuple(v // m for v in u)


def test(v, x):
    a, b, c = v
    return a * x[0] + b * x[1] + c * x[2] - (a * a + b * b + c * c) * x[3]


def orbit(p, D):
    S = lcm(D, 12)
    G, _ = load(214)
    u = tuple(i * (S // D) for i in p)
    R = {tuple((a - b + c * (S // 12)) % S for a, b, c in zip(mat(A, u), u, t)) for A, t in G}
    assert len(R) == 48
    shifts = set()
    for t in R:
        L = [[a + j * S for j in (-1, 0, 1) if -S <= a + j * S <= S] for a in t]
        shifts.update(product(*L))
    shifts.remove((0, 0, 0))
    return S, shifts


def vertices(S, W):
    # X = 2 S times the displacement of the witness from the chosen site.
    # A shift v in units 1/S imposes v.X <= v.v.
    H = sorted(t for t in W if dot(t, t) == S * S and t.count(0) == 2)
    assert len(H) == 6
    V = {x + (1,) for x in product((-S, S), repeat=3)}
    for v in sorted(W, key=lambda t: (dot(t, t), t)):
        P = {x for x in V if test(v, x) <= 0}
        if len(P) == len(V):
            continue
        for a, b in combinations(H, 2):
            y = meet(a, b, v)
            if y and all(test(h, y) <= 0 for h in H):
                P.add(y)
        V = P
        H.append(v)
    assert all(test(h, x) <= 0 for h in W for x in V)
    return sorted(V)


def faces(V, W):
    H = {}
    for h in sorted(W):
        U = [i for i, x in enumerate(V) if test(h, x) == 0]
        if len(U) < 3:
            continue
        # Any three distinct vertices on a supporting plane are noncollinear.
        # Check explicitly that their determinant from the origin is nonzero.
        a, b, c = (V[i] for i in U[:3])
        assert dot(a, cross(b, c)) != 0
        H[h] = set(U)
    return H


def cycle(U, E):
    J = [min(U)]
    while len(J) < len(U):
        W = [i for i in sorted(U) if i not in J and tuple(sorted((i, J[-1]))) in E]
        assert len(W) == (2 if len(J) == 1 else 1)
        J.append(W[0])
    assert (J[0], J[-1]) in E
    return J


def compute(p, D):
    S, W = orbit(p, D)
    V = vertices(S, W)
    H = faces(V, W)
    E = set()
    for A, B in combinations(H.values(), 2):
        J = A & B
        assert len(J) <= 2
        if len(J) == 2:
            E.add(tuple(sorted(J)))
    assert len(V) - len(E) + len(H) == 2
    volume = F(0)
    for h in H:
        J = cycle(H[h], E)
        H[h] = J
        a = V[J[0]]
        for i, j in zip(J[1:], J[2:]):
            b, c = V[i], V[j]
            volume += F(abs(dot(a, cross(b, c))), 6 * (2 * S) ** 3 * a[3] * b[3] * c[3])
    assert volume == F(1, 48)
    return S, W, V, E, H


if __name__ == "__main__":
    assert __debug__
    p, D = (9, 44, 45), 259
    S, W, V, E, H = compute(p, D)
    assert len(H) == 38
    print("Point", p, "/", D, "in Hall setting 510")
    print("Scaled displacements", len(W), "unit 1 /", S)
    print("Vertices, edges, facets", len(V), len(E), len(H))
    print("Facets by number of sides", sorted(Counter(map(len, H.values())).items()))
    print("Volume 1/48")
    print("Displacements of the 38 neighbours with number of sides")
    for t, J in H.items():
        print(*t, len(J))

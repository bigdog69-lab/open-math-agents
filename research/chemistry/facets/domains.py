"""Make and check each parameter cover before feeding it to the C++ verifier."""

from itertools import product, permutations
from math import gcd
from tables import I, mat, add, load, numbers, exceptional, hexagonal
from axes import exceptions
import sys


def translate(u, v):
    return tuple(x - y for x, y in zip(u, v))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cubes(n, G):
    """Grid of conventional cubes modulo orbit symmetries."""
    N = 8 if n in (213, 230) else 4
    assert all(all(t * N % 12 == 0 for t in d) for R, d in G)
    assert all(all(sum(map(abs, R[k : k + 3])) == 1 for k in (0, 3, 6)) for R, d in G)
    covered = set()
    shapes = []
    for step in product(range(N), repeat=3):
        C = tuple(2 * x + 1 for x in step)
        orbit = {
            tuple(x % (2 * N) for x in add(mat(R, C), tuple(t * N // 6 for t in d)))
            for R, d in G
        }
        assert C in orbit and all(all(x % 2 for x in p) for p in orbit)
        if min(orbit) < C:
            continue
        assert not covered.intersection(orbit)
        covered.update(orbit)
        cells = []
        for perm in permutations(range(3)):
            p = list(step)
            sign = [1, 1, 1]
            if N == 8:
                for j in range(3):
                    if p[j] % 2 == 0:
                        p[j] += 1
                        sign[j] = -1
            V = [tuple(p)]
            for j in perm:
                p[j] += sign[j]
                V.append(tuple(p))
            assert all(all(abs(2 * x - y) == 1 for x, y in zip(q, C)) for q in V)
            cells.append(V)
        shapes.append((1, cells))
    assert len(covered) == N**3
    return N, shapes


def separate(A, B):
    """Check disjoint interiors by a separating edge."""
    for C, D in [(A, B), (B, A)]:
        for i, (a, b) in enumerate(C):
            x, y = C[i - 1]

            def side(p):
                return (p[0] - a) * (y - b) - (p[1] - b) * (x - a)

            k = side(C[(i + 1) % 3])
            assert k
            if all(k * side(d) <= 0 for d in D):
                return True
    return False


def prisms(n, G):
    """A horizontal fundamental triangle, then 24 vertical intervals.
    Explicitly check a tiling modulo the conventional lattice.
    """
    N = 24
    P = [(0, 0), (8, 4), (8, 8)] if n == 167 else [(0, 0), (12, 0), (16, 8)]
    J = []
    for R, d in G:
        assert R[6:8] == (0, 0) and R[2] == R[5] == 0
        J.append([add(mat(R, (x, y, 0)), tuple(2 * f for f in d))[:2] for x, y in P])
    (_, _), (a, b), (c, d) = P
    assert len(J) * abs(a * d - b * c) == 2 * N * N
    assert all(-N <= v <= 2 * N for A in J for p in A for v in p)
    # All other shifts have disjoint interiors by coordinate ranges.
    for i, A in enumerate(J):
        for j, B in enumerate(J[: i + 1]):
            for x, y in product(range(-3, 4), repeat=2):
                if i != j or x or y:
                    assert separate(A, [(a + N * x, b + N * y) for a, b in B])
    L = []
    for t in range(N):
        a, b, c = [(x, y, t) for x, y in P]
        p, q, r = [(x, y, t + 1) for x, y in P]
        L.append((1, [(a, b, c, r), (a, b, q, r), (a, p, q, r)]))
    return N, L


def rectangles(n, G, B):
    """Half-turn subgroups with orthogonal periods w and e_3.
    Omitting a grid only weakens the test.
    """
    if n not in (98, 142, 167, 178, 180):
        return []
    Q = B[0]
    out = set()
    for R, t in G:
        if R[8] != -1 or R[0] * R[4] - R[1] * R[3] != -1:
            continue
        w = next(
            (i, j, 0)
            for i, j in product(range(-2, 3), repeat=2)
            if (i > 0 or i == 0 and j > 0)
            and gcd(i, j) == 1
            and mat(R, (i, j, 0)) == (-i, -j, 0)
        )
        y = mat(Q, w)
        d = dot(w, y)
        h, k = (2 * u // d for u in y[:2])
        assert d > 0 and (h * d, k * d) == (2 * y[0], 2 * y[1])
        for i, j in product(range(-3, 4), repeat=2):
            v = add(t, (12 * i, 12 * j, 0))
            if mat(R, v) != tuple(-x for x in v):
                continue
            a = h * v[0] + k * v[1]
            assert a % 2 == 0
            out.add((h, k, (a // 2) % 12, v[2]))
    return sorted(out)


def emit(n, mode):
    assert n in numbers and mode in ("general", "fixed")
    G, B = load(n)
    if mode == "fixed":
        assert n in exceptional
        N, domain = exceptions(G)
        T = []
    else:
        N, domain = (prisms if n in hexagonal else cubes)(n, G)
        T = rectangles(n, G, B)
    print(n, len(G), len(B), N, len(domain))
    for R, t in G:
        print(*R, *t)
    for M in B:
        print(*M)
    print(len(T))
    for v in T:
        print(*v)
    for h, F in domain:
        print(len(F), h)
        for V in F:
            assert all(0 <= x <= N for p in V for x in p)
            print(*(x for p in V for x in p))


if __name__ == "__main__":
    assert __debug__
    emit(int(sys.argv[1]), sys.argv[2])

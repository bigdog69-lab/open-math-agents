"""Make and check each parameter cover before feeding it to the C++ verifier."""

from itertools import product, permutations
from math import gcd
from tables import I, zero, mat, add, mul, tr, read, load, numbers, hexagonal
from fractions import Fraction as F
from itertools import combinations
import sys


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cubes(n, G):
    """Grid of conventional cubes modulo orbit symmetries."""
    N = 8 if n in (213, 214, 230) else 4
    assert all(all(t * N % 12 == 0 for t in d) for R, d in G)
    assert all(all(sum(map(abs, R[k : k + 3])) == 1 for k in (0, 3, 6)) for R, d in G)
    covered = set()
    shapes = []
    for step in product(range(N), repeat=3):
        C = tuple(2 * x + 1 for x in step)
        orbit = {
            tuple(x % (2 * N) for x in add(mat(R, C), tuple(t * N // 6 for t in d))) for R, d in G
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


def triangular(n, G):
    """Triangular tiling in hexagonal coordinates, full prism orbits."""
    N = 6

    def key(verts):
        z = sorted(verts)
        t = [(x // N) * N for x in z[0]]
        return tuple(tuple(a - b for a, b in zip(p, t)) for p in z)

    cells = {}
    for x, y, z in product(range(N), repeat=3):
        for i, j in [(1, 0), (0, 1)]:
            U = [(x, y, z), (x + i, y + j, z), (x + 1, y + 1, z)]
            W = [add(p, (0, 0, 1)) for p in U]
            a, b, c = U
            p, q, r = W
            cells[key(U + W)] = ((U + W), [(a, b, c, r), (a, b, q, r), (a, p, q, r)])
    assert len(cells) == 2 * N**3
    assert all(all(t * N % 12 == 0 for t in v) for R, v in G)
    covered = set()
    shapes = []
    for c, (V, T) in cells.items():
        if c in covered:
            continue
        orb = {key(add(mat(R, x), tuple(m * N // 12 for m in t)) for x in V) for R, t in G}
        assert c in orb and not orb.intersection(covered)
        covered.update(orb)
        shapes.append((1, T))
    assert set(cells) == covered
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
    P = [(0, 0), (8, 4), (8, 8)] if n in (148, 155, 161, 167) else [(0, 0), (12, 0), (16, 8)]
    shapes = [P]
    if n in (148, 149, 151, 155, 161, 169):
        src = 167 if n in (148, 155, 161) else 178

        def project(A):
            return {tuple(R[:2] + R[3:5] + t[:2]) for R, t in A}

        big = load(src)[0]
        assert project(G) < project(big) and len(G) * 2 == len(big)
        for R, t in big:
            if not project([(R, t)]) <= project(G) and t[:2] == (0, 0):
                B = [mat(R, (x, y, 0))[:2] for x, y in P]
                B = [
                    (
                        (x + N if min(x for x, y in B) < 0 else x),
                        (y + N if min(y for x, y in B) < 0 else y),
                    )
                    for x, y in B
                ]
                if all(0 <= x <= N for t in B for x in t):
                    shapes.append(B)
                    break
        assert len(shapes) == 2
    J = []
    for P in shapes:
        for R, d in G:
            assert R[6:8] == (0, 0) and R[2] == R[5] == 0
            J.append([add(mat(R, (x, y, 0)), tuple(2 * f for f in d))[:2] for x, y in P])
    assert (
        sum(abs((x - X) * (v - Y) - (y - Y) * (u - X)) for ((X, Y), (x, y), (u, v)) in J)
        == 2 * N * N
    )
    assert all(-N <= v <= 2 * N for A in J for p in A for v in p)
    # All other shifts have disjoint interiors by coordinate ranges.
    for i, A in enumerate(J):
        for j, B in enumerate(J[: i + 1]):
            for x, y in product(range(-3, 4), repeat=2):
                if i != j or x or y:
                    assert separate(A, [(a + N * x, b + N * y) for a, b in B])
    L = []
    for P in shapes:
        for t in range(N):
            a, b, c = [(x, y, t) for x, y in P]
            p, q, r = [(x, y, t + 1) for x, y in P]
            L.append((1, [(a, b, c, r), (a, b, q, r), (a, p, q, r)]))
    return N, L


def candidates(n):
    if n in hexagonal:
        for R, t in load(178)[0]:
            for e in (-1, 1):
                yield R[:8] + (e,)
    else:
        for s in permutations(range(3)):
            for t in product([-1, 1], repeat=3):
                yield tuple(t[i] if s[i] == j else 0 for i in range(3) for j in range(3))


def normal(n, G, H):
    yield from G
    S = set(G)
    gen = read()[n][-1]
    I0 = {R for R, d in G}
    # Work in the finite affine group modulo the integral translations.
    # Signs and permutations, or integral hexagonal automorphisms.
    C = set(candidates(n))
    for A in sorted(C):
        if not all(mul(tr(A), mul(h, A)) == h for h in H):
            continue
        if any(mul(r, A) < A for r in I0):
            continue
        B = next(u for u in C if mul(u, A) == I)
        tests = []
        for R, t in gen:
            D = mul(A, mul(R, B))
            tests.append((D, mat(A, t)))
        if not all(D in I0 for D, b in tests):
            continue
        for s in product(range(0, 12, 1 if n in hexagonal else 3), repeat=3):
            if not all(
                (D, tuple((x + y - z) % 12 for x, y, z in zip(b, s, mat(D, s)))) in S
                for D, b in tests
            ):
                continue
            for R, t in G:
                yield (mul(R, A), tuple(x % 12 for x in add(mat(R, s), t)))


def cut(n, N, root, G, B):
    # Canonicalise by integral translation and ordering of vertices.
    def key(points):
        Q = sorted(points)
        v = tuple((x // N) * N for x in Q[0])
        return tuple(tuple(x - y for x, y in zip(p, v)) for p in Q)

    V = [t for (h, w) in root for t in w]
    op = sorted(
        {
            (A, tuple(x * N // 12 for x in b))
            for A, b in normal(n, G, B)
            if all(x * N % 12 == 0 for x in b)
        }
    )
    # Independently check every symmetry used for deletion, including
    # the effect of conjugation on the full finite group.
    for A, t in op:
        inv = next(C for C in candidates(n) if mul(A, C) == I)
        assert mul(inv, A) == I
        assert all(mul(tr(A), mul(h, A)) == h for h in B)
        assert all(x * 12 % N == 0 for x in t)
        b = tuple(x * 12 // N for x in t)
        conjugates = set()
        for R, r in G:
            L = mul(A, mul(R, inv))
            c = tuple((i + j - k) % 12 for i, j, k in zip(mat(A, r), b, mat(L, b)))
            conjugates.add((L, c))
        assert conjugates == set(G)
    table = {key(w): i for i, w in enumerate(V)}
    assert len(table) == len(V)
    skip = set()
    U = []
    for i, w in enumerate(V):
        if i in skip:
            continue
        U.append((1, [w]))
        for A, b in op:
            t = key(add(mat(A, p), b) for p in w)
            if t in table:
                skip.add(table[t])
    assert len(skip) == len(V)
    return U


def scaled(a, v):
    return tuple(a * t for t in v)


def tests(n):
    G, H = load(n)
    trans = {t for R, t in G if R == I}
    if n == 70:
        H = [(1, 0, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 1, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0, 1)]
    Q = tuple(map(sum, zip(*H)))

    def minus(R, w):
        return mat(R, w) == scaled(-1, w)

    def coord(w):
        z = mat(Q, w)
        d = dot(w, z)
        a = tuple(F(24 * t, d) for t in z)
        if any(x.denominator != 1 for x in a):
            return None
        a = tuple(map(int, a))
        for B in H:
            if scaled(dot(w, mat(B, w)), a) != scaled(24, mat(B, w)):
                return None
        return a

    seen = set()
    shifts = [scaled(12, z) for z in product(range(-1, 2), repeat=3)]
    T = {add(t, z) for t in trans for z in shifts}
    T = sorted(w for w in T if w > zero and max(map(abs, w)) <= 12 and coord(w))
    for R, t in G:
        if sum(R[::4]) != -1 or mul(R, R) != I:
            continue
        V = [v for v in T if minus(R, v)]
        for i, j in combinations(V, 2):
            if any(dot(i, mat(B, j)) for B in H):
                continue
            a, b = coord(i), coord(j)
            assert dot(a, i) == dot(b, j) == 24 and dot(a, j) == dot(b, i) == 0
            for z in shifts:
                u = add(t, z)
                if not minus(R, u):
                    continue
                assert scaled(24, u) == add(scaled(dot(a, u), i), scaled(dot(b, u), j))
                m = dot(a, u)
                k = dot(b, u)
                if m % 2 or k % 2:
                    continue
                seen.add((*a, m // 2 % 12, *b, k // 2 % 12))
    return sorted(seen)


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
            if (i > 0 or i == 0 and j > 0) and gcd(i, j) == 1 and mat(R, (i, j, 0)) == (-i, -j, 0)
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


def verify_grids(grids, G, H):
    """Reconstruct actual periods and an affine half-turn for every row."""
    periods = {
        add(t, scaled(12, z)) for R, t in G if R == I for z in product(range(-3, 4), repeat=3)
    }

    def vector(a):
        (w,) = [
            w
            for w in periods
            if dot(a, w) == 24
            and all(scaled(dot(w, mat(h, w)), a) == scaled(24, mat(h, w)) for h in H)
        ]
        return w

    for row in grids:
        a, b = row[:3], row[4:7]
        i, j = vector(a), vector(b)
        assert dot(a, j) == dot(b, i) == 0
        off = add(scaled(row[3], i), scaled(row[7], j))
        assert all(k % 12 == 0 for k in off)
        t = tuple(k // 12 % 12 for k in off)
        assert any(
            u == t
            and mul(R, R) == I
            and sum(R[::4]) == -1
            and mat(R, i) == scaled(-1, i)
            and mat(R, j) == scaled(-1, j)
            for R, u in G
        )


def emit(n):
    assert n in numbers
    G, B = load(n)
    if n in (148, 149, 151, 155, 161, 167, 169, 178, 180):
        N, domain = prisms(n, G)
    elif n in hexagonal:
        N, domain = triangular(n, G)
    else:
        N, domain = cubes(n, G)
    if n in (70, 88, 98, 178, 180, 214):
        domain = cut(n, N, domain, G, B)
    A = set(tests(n))
    for h, k, u, v in rectangles(n, G, B):
        a = (0, 0, 2, v, h, k, 0, u)
        A.add(a)
    T = sorted(A)
    verify_grids(T, G, B)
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
    emit(int(sys.argv[1]))

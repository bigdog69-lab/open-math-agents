"""Enumerate nontrivial, orientation-preserving stabilizers in a closed conventional cell.

When an orientation-reversing symmetry fixes the point, its entire orbit
is already an orbit of the orientation-preserving subgroup. Otherwise each
nonidentity stabilizing operation is a proper rotation. Include all axis
intersections, and omit strata fixed throughout by an improper motion.
"""

from fractions import Fraction as F
from itertools import product, combinations
from math import lcm
from tables import I, load, mat, add


def proper(g):
    a, b, c, d, e, f, h, i, j = g[0]
    return a * (e * j - f * i) - b * (d * j - f * h) + c * (d * i - e * h) == 1


def delta(R):
    return [tuple(x - y for x, y in zip(I[j : j + 3], R[j : j + 3])) for j in range(0, 9, 3)]


def scale(v, c):
    return tuple(c * x for x in v)


def dif(x, y):
    return tuple(i - j for i, j in zip(x, y))


def reduce(A, b):
    W = [list(r) + [F(z)] for r, z in zip(A, b)]
    piv = []
    for i in range(3):
        p = len(piv)
        j = next((j for j in range(p, len(W)) if W[j][i]), None)
        if j is None:
            continue
        W[j], W[p] = W[p], W[j]
        W[p] = [F(u) / W[p][i] for u in W[p]]
        for j, w in enumerate(W):
            if j != p and w[i]:
                W[j] = dif(w, scale(W[p], w[i]))
        piv.append(i)
    if any(w[3] for w in W[len(piv) :]):
        return
    assert len(piv) >= 2
    if len(piv) == 3:
        p = tuple(w[3] for w in W[:3])
        if all(0 <= x <= 1 for x in p):
            return p, p
        return
    j = next(x for x in range(3) if x not in piv)
    u = [F(0)] * 3
    d = u.copy()
    d[j] = 1
    for h, i in enumerate(piv):
        u[i] = W[h][3]
        d[i] = -W[h][j]
    lo = F(0)
    hi = F(1)
    for x, y in zip(u, d):
        if y:
            a, b = sorted((-x / y, (1 - x) / y))
            lo = max(lo, a)
            hi = min(hi, b)
        elif not 0 <= x <= 1:
            return
    if lo <= hi:
        return tuple(sorted([add(u, scale(d, t)) for t in (lo, hi)]))


def strata(G):
    pts = set()
    seg = {}
    for R, t in G:
        if R == I:
            continue
        A = delta(R)
        lim = [
            range(sum(min(i, 0) for i in v), sum(max(i, 0) for i in v) + 1 - int(q != 0))
            for v, q in zip(A, t)
        ]
        for k in product(*lim):
            b = tuple(F(i, 12) + j for i, j in zip(t, k))
            out = reduce(A, b)
            if out is None:
                continue
            pts.update(out)
            if out[0] != out[1]:
                seg[out] = A, b
    for (A, b), (C, d) in combinations(seg.values(), 2):
        out = reduce(A + C, b + d)
        if out is None:
            continue
        assert out[0] == out[1]
        pts.add(out[0])
    return pts, set(seg)


def fixed(G, p):
    return {
        (R, t) for R, t in G if all((x - y + F(u, 12)) % 1 == 0 for x, y, u in zip(mat(R, p), p, t))
    }


def inside(p, q, x):
    j = next(i for i in range(3) if p[i] != q[i])
    a = (x[j] - p[j]) / (q[j] - p[j])
    return 0 <= a <= 1 and all(y + a * (z - y) == w for y, z, w in zip(p, q, x))


def cases(n):
    G, H = load(n)
    order = len({R for R, t in G})
    if order <= 8:
        return 1, []
    pts0, line = strata([g for g in G if proper(g)])
    # Split every axis segment into open pieces, also checking all endpoints.
    if 147 <= n <= 194:
        for p, q in line:
            for a, b in zip(p, q):
                if a == b:
                    continue
                for i in range(1, 12):
                    r = (F(i, 12) - a) / (b - a)
                    if 0 < r < 1:
                        pts0.add(tuple(x + r * (y - x) for x, y in zip(p, q)))
    D = lcm(*(x.denominator for p in pts0 for x in p))
    assert all((x * D).denominator == 1 for p in pts0 for x in p)

    def integer(p):
        return tuple(int(x * D) for x in p)

    seq = []
    for p in sorted(pts0):
        f = fixed(G, p)
        if not all(map(proper, f)):
            continue
        h = len(f)
        assert h >= 2
        if order <= 4 * h:
            continue
        seq.append((h, [integer(p)] * 4))
    for p, q in sorted(line):
        mid = sorted(x for x in pts0 if inside(p, q, x))
        assert mid[0] == p and mid[-1] == q
        for w, v in zip(mid, mid[1:]):
            F0 = [(R, t) for R, t in fixed(G, w) if dif(mat(R, w), w) == dif(mat(R, v), v)]
            if not all(map(proper, F0)):
                continue
            h = len(F0)
            assert h >= 2
            if order <= 4 * h:
                continue
            seq.append((h, [integer(w), integer(v)] * 2))
    return D, seq


def emit(n):
    G, H = load(n)
    D, z = cases(n)
    if not z:
        return
    print(n, len(G), len(H), D, len(z))
    for R, t in G:
        print(*R, *t)
    for m in H:
        print(*m)
    print(0)
    for h, q in z:
        print(1, h)
        print(*(x for p in q for x in p))


if __name__ == "__main__":
    import sys

    emit(int(sys.argv[1]))

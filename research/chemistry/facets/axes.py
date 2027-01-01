"""Enumerate positive stabilizers in a closed conventional cell.

A point fixed by a nonidentity map modulo translations lies on one of
the listed segments or is isolated. Include all line intersections.
"""

from fractions import Fraction as F
from itertools import product, combinations
from math import lcm
from tables import I, load, mat, add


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
        (R, t)
        for R, t in G
        if all((x - y + F(u, 12)) % 1 == 0 for x, y, u in zip(mat(R, p), p, t))
    }


def exceptions(G):
    """Include endpoints, isolated fixed points and all intersections.
    Four copies of a point or two of each endpoint let us use one
    homogeneous calculation for every dimension.
    """
    pts, seg = strata(G)
    D = lcm(*(x.denominator for p in pts for x in p))
    assert 1536 % D == 0

    def integer(p):
        return tuple(int(x * D) for x in p)

    domains = []
    for p in sorted(pts):
        h = len(fixed(G, p))
        assert h >= 2
        domains.append((h, [(integer(p),) * 4]))
    for p, q in sorted(seg):
        # The integer shift must be the SAME at both ends.
        h = sum(1 for R, t in fixed(G, p) if dif(mat(R, p), p) == dif(mat(R, q), q))
        assert h >= 2
        domains.append((h, [(integer(p), integer(q)) * 2]))
    return D, domains

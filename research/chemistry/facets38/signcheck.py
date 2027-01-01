"""Exact sign trees for groups of required facet witnesses.

The four variables are the positive barycentric coordinates of a
nondegenerate tetrahedron. Each nonzero homogeneous split polynomial
vanishes on a set with empty interior. Thus it suffices to check its
two open signs, by persistence of every finite set of strict witnesses.
"""

from cubic import Poly, linear, det
from functools import lru_cache
from itertools import combinations_with_replacement


@lru_cache(None)
def mono(n):
    return list(combinations_with_replacement(range(4), n))


def decode(q):
    d = next(i for i in range(1, 8) if len(mono(i)) == len(q))
    assert all(type(t) is int for t in q) and any(q)
    return d, Poly((k, c) for k, c in zip(mono(d), q) if c)


def multiple(p, q):
    """Check p = q times a nonzero polynomial of nonnegative integers.
    Use multivariate division, taking the first monomial in lex order.
    """
    if not p or not q:
        return False
    h = min(q)
    if len(h) > len(min(p)):
        return False
    r = dict(p)
    while r:
        k = min(r)
        v, w = divmod(r[k], q[h])
        if w or v <= 0:
            return False
        m = list(k)
        for i in h:
            if i not in m:
                return False
            m.remove(i)
        for j, b in q.items():
            t = tuple(sorted((*j, *m)))
            r[t] = r.get(t, 0) - v * b
            if not r[t]:
                del r[t]
        assert not r or min(r) > k
    return True


def check(A, H, proof):
    assert H == [[1, 0, 0, 0, 1, 0, 0, 0, 1]]
    top, tree = proof
    assert type(top) is int and 4 <= top <= 7
    columns = {i: tuple(map(linear, zip(*Q))) for i, Q in A.items()}
    used = set()

    @lru_cache(None)
    def group(row):
        g, i, j, k, s = row
        assert s in (1, -1) and len({g, i, j, k}) == 4
        G, I, J, K = [columns[m] for m in (g, i, j, k)]
        a, b, c, d = [s * det(*v) for v in ((I, J, K), (G, J, K), (I, G, K), (I, J, G))]
        return b, c, d, b * I[3] + c * J[3] + d * K[3] - a * G[3]

    def forced(row, cs):
        b, c, d, p = group(tuple(row))
        used.add(row[0])
        # At least one of the multiplier polynomials on the strict
        # inequalities must be nonzero. The equality can have either sign.
        assert b or c or d
        for coef in [b, c, d]:
            assert not coef or coef.positive() or any(multiple(coef, q) for q in cs)
        return p

    def walk(t, cs):
        op = t[0]
        if op == "case":
            _, split, left, right = t
            n, q = decode(split)
            assert n <= top
            return walk(left, cs + [-q]) + walk(right, cs + [q])
        if op == "flat":
            p = forced(t[1], cs)
            assert not p or (-p).positive()
            return 1
        assert op == "comb" and t[1]
        total = Poly()
        for row, vec, j, w in t[1]:
            n, q = decode(vec)
            assert n <= top and type(j) is int and type(w) is int and w > 0
            if row:
                assert multiple(forced(row, cs), q)
            else:
                assert q in cs
            assert 0 <= j < len(mono(top - n))
            total = total + q * Poly({mono(top - n)[j]: w})
        assert all(c <= 0 for c in total.values())
        return 1

    steps = walk(tree, [])
    return used, steps

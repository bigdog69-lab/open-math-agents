"""Certify the nullity of the generated marked examples by integer and modular checks."""

import sys
from heapq import heapify, heappop, heappush
from math import isqrt

from analyze import dual
from lattice import allowed, belongs, classify, hnf, net


def rank_mod(g, p):
    # Sparse row reduction, with a shortest nonzero row as pivot.
    rows = [{x: 1 for x in row} for row in g]
    cols = [set(row) for row in g]
    heap = [(len(r), i) for i, r in enumerate(rows)]
    heapify(heap)
    rank = 0
    while heap:
        deg, i = heappop(heap)
        piv = rows[i]
        if not piv or deg != len(piv):
            continue
        j = min(piv, key=lambda x: len(cols[x]))
        scale = pow(piv[j], -1, p)
        rank += 1
        for k in piv:
            cols[k].remove(i)
        for h in tuple(cols[j]):
            row = rows[h]
            a = row[j] * scale % p
            for k, v in piv.items():
                x = row.get(k, 0)
                b = (x - a * v) % p
                if b:
                    if not x:
                        cols[k].add(h)
                    row[k] = b
                elif x:
                    del row[k]
                    cols[k].remove(h)
            if row:
                heappush(heap, (len(row), h))
        rows[i] = {}
        assert not cols[j]
    return rank


def second(g, D):
    # Solve the extra equations x_j=-x_k on the two unmarked neighbours.
    q = [[] for _ in g]
    for row in g:
        a, b = (v for v in row if not D[v])
        q[a].append(b)
        q[b].append(a)
    vec = [0] * len(g)
    for v, x in enumerate(D):
        if x or vec[v]:
            continue
        stack = [v]
        vec[v] = 1
        while stack:
            u = stack.pop()
            for z in q[u]:
                if not vec[z]:
                    vec[z] = -vec[u]
                    stack.append(z)
                elif vec[z] != -vec[u]:
                    return False
    assert any(vec)
    assert all(sum(vec[j] for j in r) == 0 for r in g)
    assert all(not mark or val == 0 for mark, val in zip(D, vec))
    return True


def alt36(g, D):
    # Rational rank check for the remaining exceptional case at order 36.
    from fractions import Fraction

    a = [[Fraction(int(j in r)) for j in range(len(g))] for r in g]
    rank = 0
    for j in range(len(g)):
        k = next((i for i in range(rank, len(g)) if a[i][j]), None)
        if k is None:
            continue
        a[k], a[rank] = a[rank], a[k]
        for i in range(rank + 1, len(g)):
            if a[i][j]:
                r = a[i][j] / a[rank][j]
                a[i] = [x - r * y for x, y in zip(a[i], a[rank])]
        rank += 1
    assert rank == 34
    return True


def rankcheck(g, D):
    n = len(g)
    assert all(
        len(set(row)) == 3 and i not in row and all(i in g[j] for j in row)
        for i, row in enumerate(g)
    )
    # Recover every oriented face independently from the primal rotation.
    seen = {0}
    q = [0]
    for i in q:
        for v in g[i]:
            if v not in seen:
                seen.add(v)
                q.append(v)
    assert len(q) == n
    d, f = dual(g)
    assert n - 3 * n // 2 + len(d) == 2
    assert len(d) == len(f) and sum(len(x) == 5 for x in d) == 12
    assert all(len(set(r)) == len(r) and len(r) in [5, 6] for r in d + f)
    assert all(i not in r for i, r in enumerate(d))
    assert set(D) == {0, 1} and all(sum(D[x] for x in row) == 1 for row in g)
    z = second(g, D)
    for p in [1000000007, 1000000009, 10007, 65537]:
        deficiency = n - rank_mod(g, p)
        assert deficiency >= 1 + int(z)
        if deficiency == 1:
            return 1
        if deficiency == 2 and (z or (n == 36 and alt36(g, D))):
            return 2
    raise ArithmeticError("more modular deficiency than certified")


def count(h):
    sig = sum(j for j in range(1, h + 1) if h % j == 0)
    fixed = 0
    for c in range(1, isqrt(h) + 1):
        if h % (c * c):
            continue
        j = h // (c * c)
        fixed += sum((t * t - 1) % j == 0 for t in range(j))
    return (sig + fixed - 4) // 2, sig - 3


def run(h):
    items = classify(h)
    assert (len(items), sum(map(len, items.values()))) == count(h)
    non = []
    choices = [H for H in hnf(h) if allowed(H)]
    assert len(choices) == count(h)[1]
    for key, hs in items.items():
        # Mirror K across the perpendicular to the marked axis. Compare
        # lattice equivalence with rooted-map isomorphism including reversals.
        a, b, c = hs[0]
        mirrors = [
            H
            for H in choices
            if belongs(H, 3 * a, -3 * a) and belongs(H, 3 * b + c, -3 * b - 2 * c)
        ]
        assert len(mirrors) == 1 and set(hs) == set([hs[0]] + mirrors)
        g, D = net(*hs[0])
        defect = rankcheck(g, D)
        if h >= 5:
            assert (defect == 2) == belongs(hs[0], 0, 3)
        if defect > 1:
            non.append(hs[0])
    assert len(non) == (2 if h == 4 else 1)
    print(
        12 * (h - 1),
        len(items),
        len(items) - len(non),
        len(non),
        "+".join("-".join(map(str, s)) for s in non),
        flush=True,
    )


if __name__ == "__main__":
    for p in [1000000007, 1000000009, 10007, 65537]:
        assert all(p % k for k in range(2, isqrt(p) + 1))
    for h in range(3, int(sys.argv[1]) + 1):
        run(h)

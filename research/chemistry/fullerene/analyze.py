"""Read cubic planar codes, compute exact null vectors and pair the odd faces."""

from collections import Counter
from functools import lru_cache
from pathlib import Path


def parse(f):
    t = f.read_bytes()
    while t:
        if t.startswith(b">>planar_code<<"):
            t = t[15:]
        n = t[0]
        assert 0 < n < 251
        yield [tuple(q - 1 for q in t[1 + 4 * i : 4 + 4 * i]) for i in range(n)]
        t = t[1 + 4 * n :]


def dual(a):
    edge = {}
    f = []
    for u, vs in enumerate(a):
        for v in vs:
            if (u, v) in edge:
                continue
            i, j = u, v
            r = []
            while (i, j) not in edge:
                edge[i, j] = len(f)
                r.append(i)
                i, j = j, a[j][a[j].index(i) - 1]
            assert (i, j) == (u, v)
            f.append(r)
    d = [[] for _ in f]
    for (x, y), i in edge.items():
        d[i].append(edge[y, x])
    return d, f


def profile(d):
    pent = [i for i, nb in enumerate(d) if len(nb) == 5]
    assert len(pent) == 12

    def neigh(i):
        return [j for j in d[i] if j in pent]

    unseen = set(pent)
    classes = []
    while unseen:
        q = [unseen.pop()]
        for i in q:
            for j in neigh(i):
                if j in unseen:
                    unseen.remove(j)
                    q.append(j)
        classes.append("".join(sorted(str(len(neigh(i))) for i in q)))
    dist = {}
    for j in pent:
        q = [j]
        x = {j: 0}
        for i in q:
            for w in d[i]:
                if w not in x:
                    x[w] = x[i] + 1
                    q.append(w)
        for i in pent:
            dist[j, i] = x[i]

    @lru_cache(None)
    def score(p):
        if not p:
            return 0
        return min(
            dist[p[0], p[i]] + score(p[1:i] + p[i + 1 :]) for i in range(1, len(p))
        )

    return score(tuple(pent)), ",".join(sorted(classes))


def kernel(a):
    from math import lcm

    import sympy as sp

    r = sp.SparseMatrix(
        len(a), len(a), {(i, j): 1 for i, q in enumerate(a) for j in q}
    ).nullspace()
    if len(r) != 1:
        return [0] * len(a)
    x = r[0]
    q = lcm(*(int(sp.denom(y)) for y in x))
    if sum(y > 0 for y in map(int, [t * q for t in x])) < len(a) / 2:
        q = -q
    return [int(q * y) for y in x]


def compute(a):
    d, f = dual(a)
    phi, cls = profile(d)
    x = kernel(a)
    co = Counter(x)
    form = (
        "12"
        if set(co) == {1, -2}
        else " ".join(str(j) + ":" + str(x) for j, x in sorted(co.items()))
    )
    return [phi, cls, form]


if __name__ == "__main__":
    for f in sorted(Path(".").glob("*v.pl"), key=lambda f: int(f.name[:-4])):
        for i, a in enumerate(parse(f)):
            print(len(a), i + 1, *compute(a), flush=True)

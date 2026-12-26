"""Enumerate two-valued fullerene candidates from triangular-lattice covers.

Coordinates use a positively oriented basis of unit vectors at 60 degrees.
A vertex is an O site when x-y is 2 modulo 3. The distinguished direction is
the second coordinate. The base of each marked edge has x-y equal to 1 mod 3.
"""

from collections import Counter
from itertools import combinations

P = [
    (0, 0),
    (1, 0),
    (1, 1),
    (0, 2),
    (-1, 3),
    (-2, 3),
    (-3, 3),
    (-3, 2),
    (-2, 1),
    (-1, 0),
    (-1, 1),
    (-1, 2),
    (0, 1),
    (-2, 2),
]


def norm(x, y):
    return x * x + x * y + y * y


def neighbours(p, q):
    return norm(p[0] - q[0], p[1] - q[1]) == 1


def positive(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) > (q[1] - p[1]) * (r[0] - p[0])


patch = []
for i, j, k in combinations(range(len(P)), 3):
    p, q, r = P[i], P[j], P[k]
    if neighbours(p, q) and neighbours(p, r) and neighbours(q, r):
        patch.append((i, j, k) if positive(p, q, r) else (i, k, j))
assert len(patch) == 16


def first(t):
    i = t.index(min(t))
    return t[i:] + t[:i]


def marked(x, y, up):
    # Lower endpoint of the vertical edge.
    return (x - y + (0 if up else 1)) % 3 == 1


def hnf(h):
    for a in range(1, h + 1):
        if h % a == 0:
            c = h // a
            for b in range(a):
                yield a, b, c


def belongs(H, x, y):
    a, b, c = H
    return y % c == 0 and (x - (3 * b + c) * (y // c)) % (3 * a) == 0


def allowed(H):
    return not any(belongs(H, x, y) for x, y in [(1, 1), (-2, 1), (1, -2)])


def net(a, b, c):
    # H = < (3a,0), (3b+c,c) >.  Torus periods = 2H.
    h = a * c

    def label(x, y):
        v, y = divmod(y, 2 * c)
        return y * 6 * a + (x - 2 * v * (3 * b + c)) % (6 * a)

    def rot(t):
        y, x = divmod(t, 6 * a)
        return label(-2 - x, 3 - y)

    S0 = 12 * h

    def orbit(t):
        return min(t, rot(t)) if t < S0 else t

    omit = set()
    boundary = []
    inner = set()
    for u, v in [(0, 0), (1, 0), (0, 1), (1, 1)]:
        s = 3 * a * u + (3 * b + c) * v
        t = c * v
        w = [label(x + s, y + t) for x, y in P]
        if len(set(w)) < 14:
            return
        if set(w) & inner:
            return
        if any(set(w[10:]) & set(r) for r in boundary):
            return
        inner.update(w[10:])
        for i, j, k in patch:
            p = first((w[i], w[j], w[k]))
            if p in omit:
                return
            omit.add(p)
        boundary.append(w[:10])
    if len(omit) != 64:
        return
    # Replace disks by ten triangles apiece. After folding use five triangles per S.
    sites = {}
    for disk, r in enumerate(boundary):
        for i in range(5):
            q = first((disk + S0, orbit(r[i]), orbit(r[i + 1])))
            if q in sites or len(set(q)) < 3:
                return
            sites[q] = int(i == 1)
    outside = 0
    for y in range(2 * c):
        for x in range(6 * a):
            q = label(x, y)
            u = label(x + 1, y)
            v = label(x, y + 1)
            r = label(x + 1, y + 1)
            for t, up in [((q, u, v), True), ((r, v, u), False)]:
                if first(t) in omit:
                    continue
                outside += 1
                if first(t) > first(tuple(map(rot, t))):
                    continue
                z = first(tuple(map(orbit, t)))
                if z in sites or len(set(z)) != 3:
                    return
                sites[z] = int(marked(x, y, up))
    if outside != 24 * h - 64 or len(sites) != 12 * (h - 1):
        return
    # Check a closed simple triangulation, then form the primal graph.
    ix = {}
    deg = Counter()
    for i, t in enumerate(sites):
        for x, y in zip(t, t[1:] + t[:1]):
            if (x, y) in ix:
                return
            ix[x, y] = i
            deg[x] += 1
    if len(deg) != 6 * (h - 1) + 2 or set(deg.values()) - {5, 6}:
        return
    if any((y, x) not in ix for x, y in ix):
        return
    ns = []
    D = []
    for t, v in sites.items():
        ns.append(tuple(ix[y, x] for x, y in zip(t, t[1:] + t[:1])))
        if len(set(ns[-1])) != 3:
            return
        D.append(v)
    if any(sum(D[x] for x in row) != 1 for row in ns):
        return
    return ns, D


def canonical(g, D):
    # Start at a marked triangle whose tip is a pentagon.
    # Use the directed D-to-D bond to fix the starting point and reference edge.
    # Traverse with the tip between the two unmarked neighbours.
    def length(v):
        u = next(j for j in g[v] if D[j])
        q = v
        p = g[v][(g[v].index(u) + 1) % 3]
        k = 1
        while p != v:
            k += 1
            q, p = p, g[p][(g[p].index(q) - 1) % 3]
        return k

    def walk(v, sgn):
        u = next(j for j in g[v] if D[j])
        labs = {v: 0}
        queue = [(v, u)]
        code = []
        for x, source in queue:
            r = g[x]
            z = r.index(source)
            code.append(D[x])
            for k in range(3):
                y = r[(z + sgn * k) % 3]
                if y not in labs:
                    labs[y] = len(labs)
                    queue.append((y, x))
                code.append(labs[y])
        assert len(labs) == len(g)
        return tuple(code)

    starts = [v for v in range(len(g)) if D[v] and length(v) == 5]
    assert len(starts) == 4, (len(g), starts)
    return min(walk(v, sgn) for v in starts for sgn in [-1, 1])


def classify(h):
    found = {}
    for a, b, c in hnf(h):
        result = net(a, b, c)
        assert bool(result) == allowed((a, b, c))
        if result:
            sig = canonical(*result)
            found.setdefault(sig, []).append((a, b, c))
    return found


if __name__ == "__main__":
    import sys

    for h in range(3, 1 + int(sys.argv[1])):
        found = classify(h)
        print(
            (h - 1) * 12,
            len(found),
            sum(map(len, found.values())),
            max([0] + list(map(len, found.values()))),
            flush=True,
        )

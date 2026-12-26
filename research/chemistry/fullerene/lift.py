"""Lift a marked spherical triangulation, fit the four patches and recover H."""

from collections import defaultdict
from math import gcd
from pathlib import Path

from analyze import dual, kernel, parse
from lattice import P, canonical, first, net, patch


def edges(face):
    return zip(face, face[1:] + face[:1])


def sides(faces):
    m = {}
    for i, r in enumerate(faces):
        for e in edges(r):
            assert e not in m
            m[e] = i
    assert all((y, x) in m for x, y in m)
    return m


def cover(cells):
    # Binary edge transport with odd monodromy around the four missing stars.
    # Each pentagonal face here is the link of one excised S.
    m = sides(cells)
    queue = [0]
    parent = {0: None}
    for i in queue:
        for x, y in edges(cells[i]):
            j = m[y, x]
            if j not in parent:
                parent[j] = (i, x, y)
                queue.append(j)
    assert len(queue) == len(cells)
    change = set()
    for j in reversed(queue):
        flips = sum(e in change for e in edges(cells[j]))
        if flips % 2 != (len(cells[j]) == 5):
            assert j
            i, x, y = parent[j]
            change.update([(x, y), (y, x)])
    poly = []
    holes = []
    for r in cells:
        t = 0
        path = []
        for x, y in edges(r):
            path.append((x, t))
            t ^= int((x, y) in change)
        second = [(x, 1 - s) for x, s in path]
        if len(r) == 5:
            assert t == 1
            holes.append(path + second)
        else:
            assert t == 0
            poly.extend([path, second])
    return poly, holes


def lift(g, D):
    assert all(sum(D[v] for v in r) == 1 for r in g)
    d, f = dual(g)
    assert all(len(set(row)) == len(row) and len(row) in [5, 6] for row in d)
    A = set()
    S = set()
    opposite_sites = set()
    M = set()
    rings = {}
    tri = set()
    for i, r in enumerate(d):
        v = [D[x] for x in f[i]]
        if sum(v) == 1:
            assert len(r) == 5
            S.add(i)
            k = v.index(1)
            rings[i] = tuple(r[(k + offset) % 5] for offset in [-2, -1, 0, 1, 2])
        else:
            assert sum(v) == 2
            t = [x for j, x in enumerate(r) if v[j] and v[(j + 1) % len(r)]]
            if t:
                assert len(t) == 1
                M.add((i, t[0]))
                A.add(i)
            else:
                assert len(r) == 6 and v[:3] == v[3:]
                opposite_sites.add(i)
        for x, y in edges(r):
            tri.add(first((i, x, y)))
    assert len(tri) == len(g)
    assert len(S) == 4
    Pset = {i for i in A if len(d[i]) == 5}
    assert len(Pset) == 8 and all((y, x) in M for x, y in M)
    assert {r[t] for r in rings.values() for t in [0, 3]} == Pset
    for left, a, b, r, o in rings.values():
        assert (a, b) in M and r not in d[left] and o in opposite_sites
    cells = [t for t in tri if not set(t) & S] + list(rings.values())
    poly, holes = cover(cells)
    Oo = {(v, i) for v in opposite_sites for i in range(2)}
    MM = set()
    for r in poly + holes:
        for x, y in edges(r):
            if (x[0], y[0]) in M:
                MM.update([(x, y), (y, x)])
    polygons = []
    for k, r in enumerate(holes):
        assert len(set(r)) == 10
        r = r + [(len(d) + k, i) for i in range(4)]
        polygons.append(r)
        Oo.update(r[-2:])
        MM.update([(r[10], r[11]), (r[11], r[10])])
        for i, j, z in patch:
            poly.append([r[i], r[j], r[z]])
    index = sides(poly)
    n = len(g)
    assert len(poly) == 2 * n + 24
    assert all(len(set(r) & Oo) == 1 for r in poly)
    around = defaultdict(dict)
    for x, y, z in poly:
        for a, b, c in [(x, y, z), (y, z, x), (z, x, y)]:
            around[a][b] = c
    assert len(around) == n + 12
    for u, ring in around.items():
        assert len(ring) == 6
        cyc = [next(iter(ring))]
        for _ in range(5):
            cyc.append(ring[cyc[-1]])
        assert len(set(cyc)) == 6 and ring[cyc[-1]] == cyc[0]
        if u in Oo:
            marked = [int(e in MM) for e in edges(cyc)]
            assert sum(marked) == 2 and marked[:3] == marked[3:]
        else:
            assert sum((u, x) in MM for x in cyc) == 1
    # Develop every triangle once. Adjacent triangles form a unit rhombus.
    # Compare all repeated coordinates to obtain a generating set for 2H.
    pos = {}
    periods = set()
    stack = [(polygons[0][10], polygons[0][11], P[10], P[11])]
    done = set()
    while stack:
        x, y, u, v = stack.pop()
        z = around[x][y]
        i = index[x, y]
        for a, b in [(x, u), (y, v)]:
            if a in pos:
                diff = tuple(t - r for t, r in zip(b, pos[a]))
                if diff != (0, 0):
                    periods.add(diff)
            else:
                pos[a] = b
        if i in done:
            continue
        done.add(i)
        assert (x, y) not in MM or u[0] == v[0]
        dx, dy = v[0] - u[0], v[1] - u[1]
        w = (u[0] - dy, u[1] + dx + dy)
        stack.extend([(z, y, w, v), (x, z, u, w)])
        if len(done) == 1:
            stack.append((y, x, v, u))
    assert len(done) == len(poly) and len(pos) == n + 12
    assert {x for x, (a, b) in pos.items() if (a - b) % 3 == 2} == Oo
    assert all(x % 2 == 0 and y % 2 == 0 and (x - y) % 6 == 0 for x, y in periods)
    L = [(x // 2, y // 2) for x, y in periods]
    h = (n + 12) // 12
    assert n == 12 * (h - 1)
    assert gcd(*(abs(x * v - y * u) for x, y in L for u, v in L)) == 3 * h
    c = gcd(*(y for x, y in L))
    a = h // c
    B = [
        b
        for b in range(a)
        if all((x - (3 * b + c) * (y // c)) % (3 * a) == 0 for x, y in L)
    ]
    assert len(B) == 1
    b = B[0]

    # Check the disk coordinates and four cosets explicitly modulo 2H.
    def equiv(x, y):
        return y % (2 * c) == 0 and (x - (3 * b + c) * (y // c)) % (6 * a) == 0

    centers = set()
    for r in polygons:
        a0, b0 = pos[r[10]]
        shifts = []
        for sign in [1, -1]:
            dx, dy = a0 - sign * P[10][0], b0 - sign * P[10][1]
            if all(
                equiv(pos[x][0] - sign * u - dx, pos[x][1] - sign * v - dy)
                for x, (u, v) in zip(r, P)
            ):
                sx = dx + (1 - sign) * 1
                sy = dy - (1 - sign) * 3 // 2
                shifts.append((sx, sy))
        assert shifts
        x, y = shifts[0]
        assert y % c == 0 and (x - (3 * b + c) * (y // c)) % (3 * a) == 0
        centers.add((((x - (3 * b + c) * (y // c)) // (3 * a)) % 2, (y // c) % 2))
    assert len(centers) == 4
    result = net(a, b, c)
    assert result and canonical(g, D) == canonical(*result)
    return a, b, c


if __name__ == "__main__":
    for line in Path("analysis.txt").read_text().splitlines():
        n, i, phi, cls, t, *_ = line.split()
        if t != "12":
            continue
        g = list(parse(Path(n + "v.pl")))[int(i) - 1]
        D = [int(x < 0) for x in kernel(g)]
        print(n, i, *lift(g, D), flush=True)

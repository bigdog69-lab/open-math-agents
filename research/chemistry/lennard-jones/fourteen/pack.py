"""Turn rational weights into the local inequalities. All arithmetic is exact.

This file also checks the trial, the repulsive endpoint and the unbounded
regions. The C++ replay checks the local inequalities in the compact regions.
"""

import json
import sys
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import pairwise, product
from math import factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

M = 12
L = F(4784, 100)
Q = 1 << 39
J = 8
LIMIT = 15 * J
R = 14


def pairs():
    return ((i, j) for i in range(14) for j in range(i))


def comparison(data):
    A = data["points"]
    assert len(A) == 14
    for x in A:
        assert len(x) == 3 and all(type(y) == int for y in x)

    def dist(i, j):
        return sum((x - y) ** 2 for x, y in zip(A[i], A[j]))

    D = [dist(i, j) for i, j in pairs()]
    assert min(D) > 0
    x = [F(10**24, d**3) for d in D]
    score = sum(4 * v * (1 - v) for v in x)
    assert score > L
    print("Trial, score in millionths rounded down:", int(score * 10**6))


@lru_cache(None)
def sinc(x):
    # Value and error. Taylor's theorem for sin(x) through degree 65.
    y = sum((-1) ** i * x ** (2 * i) / factorial(2 * i + 1) for i in range(33))
    return y, abs(x) ** 65 / factorial(66)


def upper(c, x):
    v, r = sinc(F(x))
    z = c * v + abs(c) * r
    return F(-(-z * Q // 1), Q)


def exp_bound(y):
    assert y >= 0
    return 1 / sum(y**i / factorial(i) for i in range(31))


def repulsive(H, a, b, k):
    assert H[0] == 0 and 12 in H
    assert 0 == a[0] and a[-1] <= F(1, 2)
    assert all(x <= y for x, y in pairwise(a))
    assert b > 0 and k > 0
    # z times a linear function minus k*(1-z^2), on 0 <= z <= 1.
    bound = F(1, 2) - a[H.index(12)]
    for i in range(len(H) - 1):
        left, right = F(H[i] - 4, J), F(H[i + 1] - 4, J)
        l, r = max(left, 0), min(right, 1)
        if l >= r:
            continue
        slope = (a[i + 1] - a[i]) / (right - left)
        c = F(1, 2) - a[i] + slope * left
        B = k - slope
        pts = [l, r]
        if B < 0:
            pts.append(min(r, max(l, -c / (2 * B))))
        bound = max(bound, max(z * (c + z * B) - k for z in pts))
    gap = 1 - M * bound - b * L / 8
    assert gap > 0
    print("Repulsive interpolation margin in billionths:", int(gap * 10**9))


def constraints(data):
    comparison(data)
    scale = data["denominator"]
    assert type(scale) == int and scale > 0
    H = data["heights"]
    assert H == sorted(set(H)) and all(type(x) == int for x in H)
    assert H[-1] < LIMIT and 12 in H

    def rd(x):
        assert type(x) == int
        return F(x, scale)

    a = list(map(rd, data["a"]))
    u = list(map(rd, data["u"]))
    n = len(H)
    assert len(a) == len(u) == n
    k = rd(data["k"])
    b = rd(data["beta"])
    repulsive(H, a, b, k)
    spec = []
    pol = []
    for g in data["spherical"] + data["polar"]:
        f = F(g["frequency"])
        assert f > 0
        plane = "fraction" in g
        rows = []
        for row in g["rows"]:
            v = [tuple(map(rd, p)) for p in row["values"]]
            h = tuple(map(rd, row["anchor"]))
            assert n == len(v) and all(len(p) == (2 if plane else 3) for p in v)
            assert len(h) == (1 if plane else 3)
            # Reflection symmetry at zero axial displacement.
            if plane:
                assert v[0][1] == 0
            else:
                assert v[0][0] == v[0][2]
            rows.append((v, h))
        if plane:
            r = F(g["fraction"])
            j = F(g["decay"])
            assert 0 <= r <= 1 and j > 0
            pol.append((f * f * (1 - r * r), f * r, j, rows))
        else:
            spec.append((f, rows))

    def pair(i, j, sg):
        C = [a[i] - sg * a[j], -u[i] - u[j]]
        for f, rows in spec:
            t = defaultdict(F)
            for V, h in rows:
                for r, s in product(range(3), repeat=2):
                    t[(r - 1) - sg * (s - 1)] += V[i][r] * V[j][s]
            C.extend(t[r] for r in range(-2, 3))
        for _, _, _, rows in pol:
            c = s = 0
            for V, h in rows:
                x, y = V[i]
                w, z = V[j]
                c += x * w + sg * y * z
                s += sg * x * z - y * w
            C.extend([c, s])
        return C

    # For a single site use a symmetric bilinear expression whose diagonal
    # equals the required quadratic. Upper enclosures at control points
    # remain upper enclosures under convex interpolation of the heights.
    constant = F(0)
    for f, rows in spec:
        for V, h in rows:
            for i, j in product(range(-2, 3), repeat=2):
                m = 2 if i == 0 else 1
                l = 2 if j == 0 else 1
                constant += upper(m * l * h[abs(i)] * h[abs(j)], f * (i - j) / 2)
    for _, _, _, rows in pol:
        for V, h in rows:
            constant += h[0] ** 2

    def site(i, j):
        C = [
            (a[i] + a[j]) / 2,
            (M - 1) * (u[i] + u[j]) / 2 + constant / (2 * M) - (1 + b * L) / M,
        ]
        for f, rows in spec:
            t = defaultdict(F)
            for V, h in rows:
                for r, s in product(range(3), repeat=2):
                    C[1] += upper(V[i][r] * V[j][s] / 2, f * (r - s) / 2)
                for r in range(3):
                    for s in range(-2, 3):
                        c = (V[i][r] + V[j][r]) * h[abs(s)] / 2
                        t[r - 1 - s] += 2 * c if s == 0 else c
            C.extend(t[r] for r in range(-3, 4))
        for _, _, _, rows in pol:
            c = s = 0
            for V, h in rows:
                x, y = V[i]
                w, z = V[j]
                C[1] += (x * w + y * z) / 2
                c += h[0] * (x + w) / 2
                s -= h[0] * (y + z) / 2
            C.extend([c, s])
        return C

    bound = (k + F(1, R) + 4 * b) / R**6
    theta = [exp_bound(j * F(4 * R**2 - 1, 4)) for _, _, j, _ in pol]

    def far(C, single):
        t = C[1] + (2 if single else 1) * bound
        h = 3 if single else 2
        p = 2
        for f, rows in spec:
            for r in range(-h, h + 1):
                t += abs(C[p]) / (f * (R - abs(F(r + int(single), 2))))
                p += 1
        for w in theta:
            t += (abs(C[p]) + abs(C[p + 1])) * w
            p += 2
        assert p == len(C)
        return t

    grid = {
        (sg, i, j): pair(i, j, sg) for i in range(n) for j in range(n) for sg in (1, -1)
    }
    upperp = max(far(C, False) for C in grid.values())
    uppers = max(far(site(i, i), True) for i in range(n))
    assert max(upperp, uppers) < 0, (upperp, uppers)
    print(
        "Tail margins in billionths, pair and site:",
        int(-upperp * 10**9),
        int(-uppers * 10**9),
    )
    # Site tail also follows between knots by convexity of the exact
    # diagonal plus absolute values of linear functions.
    for i in range(n):
        for j in range(n):
            grid[(0, i, j)] = site(i, j)
    return H, k, b, [f for f, _ in spec], [(t, q, j) for t, q, j, _ in pol], grid


def geometry(H):
    # Heights, breakpoints and interval endpoints are in units of 1/8.
    n = len(H)
    B = H + [LIMIT + H[-1] + 8]
    for i in range(n):
        d0, d1 = B[i], min(LIMIT, B[i + 1])
        yield 0, i, i, d0, d1, [[(d, d)] * 2 for d in (d0, d1)]
    for sg in (1, -1):
        for i in range(n):
            for j in range(i + 1):
                v0, v1 = B[i : i + 2]
                w0, w1 = B[j : j + 2]
                points = {0, J, LIMIT}
                for v, w in product((v0, v1), (w0, w1)):
                    points.add(max(0, min(LIMIT, v - sg * w)))

                def section(d, sg=sg, w0=w0, w1=w1, v0=v0, v1=v1):
                    x, y = sorted((d + sg * w0, d + sg * w1))
                    return max(v0, x), min(v1, y)

                points = sorted(points)
                for l, r in pairwise(points):
                    a, b = section(F(l + r, 2))
                    if a >= b:
                        continue
                    sides = []
                    for d in (l, r):
                        p, q = section(d)
                        assert p <= q
                        sides.append([(v, sg * (v - d)) for v in (p, q)])
                    assert 2 * a == sides[0][0][0] + sides[1][0][0]
                    assert 2 * b == sides[0][1][0] + sides[1][1][0]
                    yield sg, i, j, l, r, sides
    # Both heights above the last knot are constant for all scalar weights.
    # At every d <= LIMIT a representative is covered by the artificial cap.


def build(H, G, job):
    sg, i, j, _l, _r, sides = job

    def weights(i, z):
        if i == len(H) - 1:
            assert z >= H[-1]
            return [(i, 1)]
        a, b = H[i : i + 2]
        assert a <= z <= b
        return [
            (t, v) for t, v in ((i, F(b - z, b - a)), (i + 1, F(z - a, b - a))) if v
        ]

    def table(key):
        g, f = key
        return sides[g][f]

    @lru_cache(None)
    def value(u, v):
        L = weights(i, u)
        W = weights(j, v)
        terms = [(x * y, G[sg, k, h]) for k, x in L for h, y in W]
        if len(terms) == 1:
            return terms[0][1]
        return [sum(c * v[k] for c, v in terms) for k in range(len(terms[0][1]))]

    def sample(a, b):
        return value(table(a)[0], table(b)[1])

    def bernstein(h, k):
        # The bidegree is (2,2). Form each Bernstein coefficient by
        # averaging the corresponding products of bilinear coordinates.
        vs = [
            sample((a, c), (h - a, k - c))
            for a, c in product(range(2), repeat=2)
            if 0 <= h - a <= 1 and 0 <= k - c <= 1
        ]
        if len(vs) == 1:
            return vs[0]
        return [sum(v, F(0)) / len(vs) for v in zip(*vs)]

    rows = []
    for k in range(3 if sg else 1):
        left, mid, right = (bernstein(h, k) for h in range(3))
        rows.append(
            [[a, 2 * (b - a), a - 2 * b + c] for a, b, c in zip(left, mid, right)]
        )
    return rows


def dump(data, path):
    H, k, b, spec, pol, G = constraints(data)
    jobs = list(geometry(H))

    def encode(x):
        return (x * Q) // 1

    with Path(path).open("w") as out:
        print(Q, len(spec), len(pol), len(jobs), encode(k), encode(b), file=out)
        print(*(encode(f * f) for f in spec), file=out)
        for f, q, h in pol:
            print(encode(f), encode(q), encode(h), file=out)
        for job in jobs:
            rows = build(H, G, job)
            print(*job[:5], file=out)
            for row in rows:
                print(*(encode(a) for term in row for a in term), file=out)
    print("Compact pieces:", len(jobs), flush=True)


if __name__ == "__main__":
    with Path(sys.argv[1]).open() as file:
        dump(json.load(file), sys.argv[2])

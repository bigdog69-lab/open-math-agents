"""Check the finite graph part of the near-contact shell theorem.

Python 3.10+, standard library. All pruning comparisons are integer or rational.
The cap and marked-point calculations are separate.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import factorial


def require(cond):
    if not cond:
        raise ArithmeticError("failed comparison")


vertices = range(12)
pairs = tuple(combinations(vertices, 2))


def angular_constants():
    R = F(1001, 1000)
    C = F(2240**2 - 1024**2, 2240**2 + 1024**2)
    # For d <= 1.306, the cosine to a direction at distance r in [1,R]
    # is bounded above by d/2 + (R^2-1)/2.
    d = F(1306, 1000)
    require(d / 2 + (R**2 - 1) / 2 < C)
    lo, hi, far = F(4989, 10000), F(5011, 10000), F(153, 1000)
    require(lo < 1 - R**2 / 2)
    require(F(501, 1000) > 1 - (1 - (R - 1) ** 2) / (2 * R**2))
    require(F(149, 1000) > 1 - (d**2 - (R - 1) ** 2) / (2 * R**2))
    height = lambda p: F(1024**2 - p**2, 1024**2 + p**2)
    require(height(1192) < -F(149, 1000))
    require(height(1768) > -lo)
    require(height(1776) < -F(501, 1000))

    # Machin's identity and alternating series through a negative term.
    def bounds(n):
        val = sum(F((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for i in range(12))
        return val, val + F(1, 25 * n**25)

    a, b = bounds(5)
    c, e = bounds(239)
    lower, upper = 16 * a - 4 * e, 16 * b - 4 * c

    def cos_bound(deg, above):
        t = (lower if above else upper) * deg / 180
        return sum(
            (-1) ** j * t ** (2 * j) / factorial(2 * j) for j in range(11 if above else 12)
        )

    require((hi - lo**2) / (1 - lo**2) < cos_bound(70, False))
    require((lo - hi**2) / (1 - hi**2) > cos_bound(71, True))
    require((far - lo**2) / (1 - lo**2) < cos_bound(97, False))
    # Two common neighbours on the same side of the plane of the pair
    # would have chord squared < 0.03.
    require(2 - 2 * hi > F(998, 1000) ** 2)
    require((hi - lo) / F(998, 1000) < F(3, 1000))
    require(2 * (hi - lo) / (2 * lo) < F(5, 1000))
    require(5**2 + 6**2 + 2 * (5 + 6) * 1000 < 30000)
    # For adjacent endpoints let s be the length of their sum.
    a, b = F(173, 100), F(1734, 1000)
    require(a * a < 2 + 2 * lo and 2 + 2 * hi < b * b)
    require(F(575, 1000) < 2 * lo / b and 2 * hi / a < F(58, 100))
    require(F(81, 100) ** 2 < 1 - F(58, 100) ** 2 - F(3, 1000) ** 2)
    require(F(82, 100) ** 2 > 1 - F(575, 1000) ** 2)
    require(2 * F(58, 100) - 2 * a / 3 < F(7, 1000))
    require(2 * b / 3 - 2 * F(575, 1000) < F(7, 1000))
    require(7 * 7 + 6 * 6 + 10 * 10 < 30 * 30)


def add(graph, i, j):
    graph[i] |= 1 << j
    graph[j] |= 1 << i


def joined(graph, i, j):
    return bool(graph[i] & (1 << j))


def elements(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def viable(g):
    # Adding edges can only increase the number of common neighbours.
    deg = [v.bit_count() for v in g]
    for i, j in pairs:
        common = g[i] & g[j]
        if common.bit_count() > 2:
            return False
        if common.bit_count() == 2 and joined(g, i, j):
            k, l = elements(common)
            if joined(g, k, l):
                return False  # four-clique
    for i in vertices:
        if deg[i] > 4:
            return False
        if deg[i] == 4:
            link = list(elements(g[i]))
            edges = sum(joined(g, j, k) for j, k in combinations(link, 2))
            unfilled = sum(deg[j] < 4 for j in link)
            if edges > 3 or edges + unfilled * (unfilled - 1) // 2 < 2:
                return False
    return True


def extend(graph, i, used):
    # The first unused label is used whenever a new vertex is reached.
    # Connectedness makes these extensions exhaustive up to relabelling.
    if i == used:
        if used == 12:
            yield graph
        return
    need = 4 - graph[i].bit_count()
    eligible = [
        j
        for j in range(i + 1, used)
        if not (i <= 4 and j <= 4) and not joined(graph, i, j) and graph[j].bit_count() < 4
    ]
    for old in range(min(len(eligible), need) + 1):
        end = used + need - old
        if end > 12:
            continue
        for chosen in combinations(eligible, old):
            g = graph.copy()
            for v in chosen:
                add(g, i, v)
            for v in range(used, end):
                add(g, i, v)
            if viable(g):
                yield from extend(g, i + 1, end)


def graphs():
    for link in ([(1, 2), (3, 4)], [(1, 2), (2, 3)], [(1, 2), (2, 3), (3, 4)]):
        g = [0] * 12
        for j in range(1, 5):
            add(g, 0, j)
        for u, v in link:
            add(g, u, v)
        yield from extend(g, 1, 5)


def faces(g):
    triangles = squares = 0
    for i, j in pairs:
        m = g[i] & g[j]
        if joined(g, i, j):
            triangles += m.bit_count()
        elif m.bit_count() == 2:
            k, l = elements(m)
            if not joined(g, k, l):
                squares += 1
    require(triangles % 3 == 0 and squares % 2 == 0)
    return triangles // 3, squares // 2


def gram_test(g):
    # Every dot product is scaled by 10,000. Bounds are on real values,
    # so divisions below round OUTWARDS even when the numerator is negative.
    low = [
        [10000 if i == j else 4989 if joined(g, i, j) else -10000 for j in vertices]
        for i in vertices
    ]
    high = [
        [10000 if i == j else 5011 if joined(g, i, j) else 1530 for j in vertices]
        for i in vertices
    ]
    constraints = []
    for i, j in pairs:
        common = g[i] & g[j]
        if joined(g, i, j) and common.bit_count() == 2:
            k, l = elements(common)
            constraints.append(((i, -2), (j, -2), (k, 3), (l, 3)))
    for _ in range(50):
        changed = False
        for row in constraints:
            for a in vertices:
                for u, c in row:
                    # Isolate c*G[a,u] in |3G[a,k]+3G[a,l]-2G[a,i]-2G[a,j]| <= 900.
                    left, right = -900, 900
                    for v, b in row:
                        if v == u:
                            continue
                        x, y = b * low[a][v], b * high[a][v]
                        left -= max(x, y)
                        right -= min(x, y)
                    if c < 0:
                        left, right, c = -right, -left, -c
                    l, r = left // c, -((-right) // c)
                    if l > high[a][u] or r < low[a][u]:
                        return False
                    if l > low[a][u]:
                        low[a][u] = low[u][a] = l
                        changed = True
                    if r < high[a][u]:
                        high[a][u] = high[u][a] = r
                        changed = True
        if not changed:
            break
    return True


def template(shift):
    # Six equatorial sites and a triangle on either side.
    g = [0] * 12
    for i in range(6):
        add(g, i, (i + 1) % 6)
    for start, offset in ((6, 0), (9, shift)):
        for i in range(3):
            add(g, start + i, start + (i + 1) % 3)
            for j in range(2):
                add(g, start + i, (2 * i + offset + j) % 6)
    return g


def iso(g, h):
    # Search for a bijection preserving all adjacencies.
    image = []

    def go(i):
        if i == 12:
            return True
        for j in vertices:
            if j in image:
                continue
            if all(joined(g, i, k) == joined(h, j, v) for k, v in enumerate(image)):
                image.append(j)
                if go(i + 1):
                    return True
                image.pop()
        return False

    return go(0)


def main():
    angular_constants()
    freq, passed, identified = Counter(), Counter(), Counter()
    fcc, hcp = template(1), template(0)
    require(not iso(fcc, hcp))
    for g in graphs():
        t, h = faces(g)
        freq[t, h] += 1
        if 2 * t + h < 22:
            continue
        passed[t, h] += 1
        if not gram_test(g):
            continue
        kind = "FCC" if iso(g, fcc) else "HCP" if iso(g, hcp) else None
        require(kind is not None)
        identified[kind] += 1
    print("Graph completions", sum(freq.values()))
    print("After the face bound", sorted(passed.items()))
    print("After the inner product bounds", sorted(identified.items()))
    require(sum(freq.values()) == 836 and identified == {"FCC": 8, "HCP": 18})
    print("All surviving graphs are classified.")


if __name__ == "__main__":
    main()

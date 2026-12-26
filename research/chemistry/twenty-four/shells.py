"""Check the finite graph part of the near-contact shell theorem.

Python 3.10+, standard library. All pruning comparisons are integer or rational.
The degree-five case is covered in count.py.
"""

from collections import Counter
from itertools import combinations


def require(cond):
    if not cond:
        raise ArithmeticError("failed comparison")


vertices = range(12)
pairs = tuple(combinations(vertices, 2))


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
            if edges > 3:
                return False
    return True


# Exact maxima and the test edge counts. At n=12 also classify equality.
MAX = (0, 0, 1, 3, 5, 7, 9, 11, 13, 15, 18, 20, 24)


def target(n):
    return MAX[n] + int(n < 12)


def setup(n):
    m = target(n)
    require(MAX[n - 1] + 1 < m)
    require(all(MAX[k] + MAX[n - k] < m for k in range(1, n)))
    require(3 * (8 - 4 * n + 2 * m) > n)


def extend(graph, i, used, n, deficit, root):
    # Labels 0,...,used-1 have been reached. The sum of 4 - degree
    # over the unprocessed vertices must equal deficit.
    if i == used:
        if i == n and deficit == 0:
            yield graph
        return
    if deficit > 2 * (n - i):
        return
    available = 4 - graph[i].bit_count()
    eligible = [
        j
        for j in range(i + 1, used)
        if not (i <= root and j <= root)
        and not joined(graph, i, j)
        and graph[j].bit_count() < 4
    ]
    for missing in range(min(2, available, deficit) + 1):
        need = available - missing
        for previous in range(min(len(eligible), need) + 1):
            end = used + need - previous
            if end > n:
                continue
            for chosen in combinations(eligible, previous):
                g = graph.copy()
                for v in chosen:
                    add(g, i, v)
                for v in range(used, end):
                    add(g, i, v)
                if viable(g):
                    yield from extend(g, i + 1, end, n, deficit - missing, root)


def graphs(n):
    for root, link in [
        (3, [(1, 2), (2, 3)]),
        (4, [(1, 2), (3, 4)]),
        (4, [(1, 2), (2, 3)]),
        (4, [(1, 2), (2, 3), (3, 4)]),
    ]:
        deficit = 4 * n - 2 * target(n) - (4 - root)
        if deficit < 0:
            continue
        g = [0] * 12
        for j in range(1, root + 1):
            add(g, 0, j)
        for u, v in link:
            add(g, u, v)
        yield from extend(g, 1, root + 1, n, deficit, root)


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
        [
            10000
            if i == j
            else -2600
            if not joined(g, i, j) and max(g[i].bit_count(), g[j].bit_count()) == 5
            else 5011
            for j in vertices
        ]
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
                if not g[a]:  # unused label or isolated vertex
                    continue
                for u, c in row:
                    # Isolate c*G[a,u] in |3G[a,k]+3G[a,l]-2G[a,i]-2G[a,j]| <= 210.
                    left, right = -210, 210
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


def admissible(g):
    # Each triangle or induced four-cycle at a vertex fills one
    # consecutive angle below 71 or 142 degrees, respectively.
    for i, mask in enumerate(g):
        degree = mask.bit_count()
        if degree < 2:
            continue
        twice = squares = 0
        for j in vertices:
            if i == j:
                continue
            both = mask & g[j]
            if joined(g, i, j):
                twice += both.bit_count()
            elif both.bit_count() == 2:
                a, b = elements(both)
                squares += int(not joined(g, a, b))
        triangles = twice // 2
        if triangles + squares > degree:
            return False
        if triangles + squares == degree and 71 * triangles + 142 * squares <= 360:
            return False
    return True


def run(n):
    setup(n)
    m = target(n)
    f = m + 2 - n
    fcc, hcp = template(1), template(0)
    count = planar = angles = 0
    ids = Counter()
    for g in graphs(n):
        count += 1
        t, q = faces(g)
        if 2 * t + q < 5 * f - 2 * m or t < 4 * f - 2 * m:
            continue
        planar += 1
        if not admissible(g):
            continue
        angles += 1
        if not gram_test(g):
            continue
        if n < 12:
            # Every other face now has exactly five edges.
            p = f - t - q
            require(3 * t + 4 * q + 5 * p == 2 * m)
            require((n, t, q, p) in ((9, 5, 3, 1), (9, 6, 1, 2), (11, 6, 6, 0), (11, 8, 2, 2)))
            ids[t, q, p] += 1
        else:
            kind = "FCC" if iso(g, fcc) else "HCP" if iso(g, hcp) else None
            require(kind is not None)
            ids[kind] += 1
    print("Degree <=4", n, m, count, planar, angles, dict(ids), flush=True)
    if n == 12:
        require(ids == {"FCC": 8, "HCP": 18})


if __name__ == "__main__":
    require(not iso(template(1), template(0)))
    for n in range(6, 13):
        run(n)

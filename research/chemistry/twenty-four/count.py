"""Check a degree-five vertex at each of the test edge counts."""

from bisect import bisect_left
from itertools import combinations
from pathlib import Path

from grid import S, T, U, check, table
from shells import add, admissible, elements, gram_test, joined, pairs, target

F = 10**9


def components(span):
    # Intervals for height and transverse radius, scaled by F.
    l, r = 4 * span[0], 4 * span[1]

    def h(x):
        return (S * S - x * x) * F // (S * S + x * x)

    def z(x):
        return 2 * S * x * F // (S * S + x * x)

    return (h(r), h(l) + 1), (min(z(l), z(r)), F if l <= S <= r else max(z(l), z(r)) + 1)


def products(x, y):
    (l, r), (v, w) = x
    (u, p), (q, y) = y
    e = (l * u, l * p, r * u, r * p)
    return min(e), max(e), v * q, w * y


def profiles(file, n):
    for line in Path(file).read_text().splitlines():
        a = list(map(int, line.split()))
        check(len(a) == 2 * n + n * n)
        box = [a[i : i + 2] for i in range(0, 2 * n, 2)]
        d = [a[i : i + n] for i in range(2 * n, len(a), n)]
        yield box, d


def possible(N, box, d):
    for i, j in combinations(range(len(box)), 2):
        _, r, b, c = products(components(box[i]), components(box[j]))
        k = min(d[i][j], d[j][i] + T)
        check(0 <= k <= T // 2)
        z = N[T // 2 - k]
        if r * U + (c if z > 0 else b) * z >= 4989 * F * F * U // 10000:
            yield i, j


def small(g):
    if any(x.bit_count() > 5 for x in g):
        return False
    for i, j in pairs:
        m = g[i] & g[j]
        if m.bit_count() > 2:
            return False
        if joined(g, i, j) and m.bit_count() == 2 and joined(g, *elements(m)):
            return False
    return True


def exclude(box, d, g):
    global nodes
    nodes += 1
    n = len(box)
    V = range(n)
    slices = [components(b) for b in box]
    # Update the minimum angular separation using the current widths.
    for i, j in combinations(V, 2):
        z = min(grid[u][v] for u in box[i] for v in box[j])
        d[i][j] = max(d[i][j], z)
        d[j][i] = max(d[j][i], z - T)
    for rep in range(30):
        changed = False
        for i, j in combinations(V, 2):
            if not joined(g, i, j):
                continue
            l, r, b, c = products(slices[i], slices[j])
            # A selected edge needs N[half-k] * z >= x for
            # a transverse product z in [b,c].
            x = (4989 * F**2 // 10000 - r) * U
            den = c if x > 0 else b
            if den == 0:
                if x > 0:
                    return True
                continue
            k = T // 2 - bisect_left(N, -(-x // den))
            if k < 0:
                return True
            # The ordered difference must be <=k or >=T-k.
            if d[i][j] > k and d[j][i] + T > k:
                return True
            if d[i][j] > k and d[i][j] < T - k:
                d[i][j] = T - k
                changed = True
            if d[j][i] + T > k and d[j][i] < -k:
                d[j][i] = -k
                changed = True
        if rep and not changed:
            break
        for k in V:
            for i in V:
                for j in V:
                    d[i][j] = max(d[i][j], d[i][k] + d[k][j])
            if any(d[i][i] > 0 for i in V):
                return True
    size, i = max((y - x, i) for i, (x, y) in enumerate(box))
    if size <= 1:
        return False
    l, r = box[i]
    mid = (l + r) // 2
    for part in ((l, mid), (mid, r)):
        child = box.copy()
        child[i] = part
        if not exclude(child, [row.copy() for row in d], g):
            return False
    return True


def run(file, n):
    global nodes
    nodes = 0
    extra = target(n + 1) - 5
    total = enough = graphs = pruned = angular = survive = 0
    for box, d in profiles(file, n):
        total += 1
        E = list(possible(N, box, d))
        if len(E) < extra:
            continue
        enough += 1
        star = [0] * 12
        for i, (a, b) in enumerate(box):
            check(0 <= a < b <= 198 or 442 <= a < b <= 444)
            if a >= 442:
                add(star, i, 11)
        check(star[11].bit_count() == 5)
        for i, j in E:
            add(star, i, j)
        for gone in combinations(E, len(E) - extra):
            graphs += 1
            g = star.copy()
            for i, j in gone:
                g[i] ^= 1 << j
                g[j] ^= 1 << i
            if not small(g):
                continue
            pruned += 1
            if not admissible(g):
                continue
            angular += 1
            if gram_test(g):
                survive += 1
                check(exclude(box, [r.copy() for r in d], g))
    print(
        "Degree five",
        n + 1,
        extra + 5,
        total,
        enough,
        graphs,
        pruned,
        angular,
        survive,
        nodes,
        flush=True,
    )


def read(path):
    grid = [[0] * 561 for _ in range(561)]
    with open(path) as f:
        check(list(map(int, next(f).split())) == [T, 2240, 4])
        for i in range(561):
            for j in range(i + 1):
                grid[i][j] = grid[j][i] = int(next(f))
        check(not f.read().strip())
    return grid


if __name__ == "__main__":
    N = table()
    grid = read("grid.txt")
    for n in range(7, 12):
        run(f"{n}.txt", n)

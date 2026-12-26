"""Finish the four remaining boxes for a marked point of degree at most three."""

import sys
from bisect import bisect_left
from itertools import combinations
from pathlib import Path

from grid import S, T, U, check, table

F = 10**9
V = range(11)
pairs = tuple(combinations(V, 2))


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


def exclude(box, d):
    global nodes
    nodes += 1
    slices = [components(b) for b in box]
    for i, j in pairs:
        g = min(grid[u][v] for u in box[i] for v in box[j])
        d[i][j] = max(d[i][j], g)
        d[j][i] = max(d[j][i], g - T)

    for rep in range(30):
        improved = False
        for i, j in pairs:
            l, r, b, c = products(slices[i], slices[j])
            # k is a lower bound for the circular label distance.
            k = min(d[i][j], d[j][i] + T)
            if k > T // 2:
                return True
            check(k >= 0)
            # cos(theta) = -cos(pi-theta) <= N[half-k]/U.
            upper = N[T // 2 - k]
            if r * U + upper * (c if upper > 0 else b) >= 4989 * F**2 * U // 10000:
                continue
            # A near pair is impossible. Relax the far threshold to .153.
            # If K is the actual circular label distance then
            # N[K] times the transverse product must be at least x.
            x = (l - 153 * F**2 // 1000) * U
            den = c if x > 0 else b
            if den == 0:
                if x > 0:
                    return True
                continue
            g = bisect_left(N, -(-x // den))
            if g > T // 2 or max(d[i][j], d[j][i] + T) > T - g:
                return True
            if g > k:
                d[i][j] = max(g, d[i][j])
                d[j][i] = max(g - T, d[j][i])
                improved = True
        if rep and not improved:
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
    m = (l + r) // 2
    for span in ((l, m), (m, r)):
        child = box.copy()
        child[i] = span
        if not exclude(child, [row.copy() for row in d]):
            return False
    return True


def main(grid_file, input_file):
    global nodes, N, grid
    N = table()
    grid = [[0] * 561 for _ in range(561)]
    with open(grid_file) as f:
        check(list(map(int, next(f).split())) == [T, 2240, 4])
        for i in range(561):
            for j in range(i + 1):
                grid[i][j] = grid[j][i] = int(next(f))
        check(not f.read().strip())
    records = Path(input_file).read_text().splitlines()
    check(len(records) == 4)
    counts = []
    for line in records:
        a = list(map(int, line.split()))
        check(len(a) == 143)
        box = [a[i : i + 2] for i in range(0, 22, 2)]
        check(all(0 <= l < r <= 444 for l, r in box))
        d = [a[i : i + 11] for i in range(22, len(a), 11)]
        nodes = 0
        check(exclude(box, d))
        counts.append(nodes)
    print("Final boxes excluded. Nodes in each tree", counts)
    check(counts == [47, 1, 45, 1])


if __name__ == "__main__":
    main(*sys.argv[1:])

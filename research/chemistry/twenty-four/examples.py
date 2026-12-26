"""Exact extremizers. All dot products are rational."""

from fractions import Fraction as F
from itertools import combinations

from metric import frame
from shells import MAX, require


def dot(x, y):
    # Three coordinate weights sqrt(3)/2, sqrt(6)/2, 1/2.
    a, b, c = x
    u, v, w = y
    return F(3 * a * u + 6 * b * v + c * w, 4)


def fans():
    p = [(0, 0, 2)]
    a, b = F(1), F(0)
    for _ in range(5):
        p.append((a, b, 1))
        a, b = (a - 4 * b) / 3, (2 * a + b) / 3
    x, y = p[1], p[5]
    t = dot(x, y)
    require(t == F(11, 27))
    for i in (0, 2, 3, 4):
        z = p[i]
        r, s = dot(x, z), dot(y, z)
        u = (r - t * s) / (1 - t * t)
        v = (s - t * r) / (1 - t * t)
        p.append(tuple(2 * (u * xi + v * yi) - zi for xi, yi, zi in zip(x, y, z, strict=True)))
    return p


def verify(g, n):
    require(len(g) == n)
    require(all(g[i][i] == 1 for i in range(n)))
    vals = [g[i][j] for i, j in combinations(range(n), 2)]
    require(all(v <= F(1, 2) for v in vals))
    require(vals.count(F(1, 2)) == MAX[n])


def check():
    p = fans()
    for n in range(1, 11):
        verify([[dot(x, y) for x in p[:n]] for y in p[:n]], n)
    for shift in (0, 1):
        for n in (11, 12):
            P = frame(shift)[:n]
            verify(
                [
                    [
                        F(sum(a * b * w for a, b, w in zip(x, y, (1, 3, 6), strict=True)), 36)
                        for x in P
                    ]
                    for y in P
                ],
                n,
            )
    print("Sharp examples", MAX[1:], flush=True)


if __name__ == "__main__":
    check()

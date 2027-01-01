"""Render all 38 faces by adjacency. Geometry of this drawing is schematic.

Vertices are ordered by the exact example in example.py. The placement
started with a circular outer boundary and barycentric coordinates.
The interior was then adjusted for legibility. Check each polygon and
the aggregate area in integer arithmetic before drawing.
"""

from pathlib import Path
from example import compute
from collections import Counter

drawing = """10000000 0
-4338837 -9009689
6234898 7818315
3766067 5637272
9749279 2225209
7818315 6234898
3579250 -42193
9749279 -2225209
-2438838 -7949481
4338837 9009689
4362130 -3006715
6234898 -7818315
1222794 8737191
3931114 -1892968
2766135 6969524
3100207 -3030168
4338837 -9009689
726504 -9137414
3291482 -2050125
0 -10000000
6312878 -3079426
3759704 -6399859
9009689 -4338837
2225209 9749279
3533896 -755090
-2225209 -9749279
3793385 7643671
1939185 -6356404
7634536 -3896223
1213410 424416
-7818315 -6234898
3418323 1090898
4018111 2762486
4180523 3468629
-566659 -1502701
3225621 6418958
-2315428 -5311342
-6234898 -7818315
7818315 -6234898
2225209 -9749279
2619717 -4570605
3554909 2132230
1225116 -8082474
4293112 4273273
0 10000000
9009689 4338837
214555 -168534
-9009689 -4338837
-7187296 -26896
-3281108 5364107
-2630812 -351782
-6234898 7818315
-3008793 6911197
-3467738 3957227
-10000000 0
-2994541 1389231
-4168340 1373681
-2390276 -1220735
-5190486 2082216
-6217223 -2856817
-9749279 -2225209
-9009689 4338837
-4434792 8135190
-7818315 6234898
-4338837 9009689
-2639815 8341909
-5032403 6302294
-2225209 9749279
-3184970 5973894
-9749279 2225209"""


def layout(V, E, H):
    A = [tuple(map(int, row.split())) for row in drawing.splitlines()]
    assert len(A) == len(V) == len(set(A))
    outer = max(H.values(), key=len)

    def cross(u, v, w):
        x, y = A[u]
        a, b = A[v]
        c, d = A[w]
        return (a - x) * (d - y) - (b - y) * (c - x)

    used = Counter()

    def check(J, exterior):
        sign = 1 if cross(*J[:3]) > 0 else -1
        if sign < 0:
            J = J[::-1]
        for i, b in enumerate(J):
            a = J[i - 1]
            assert (min(a, b), max(a, b)) in E
            for v in range(len(A)) if exterior else J:
                if v != a and v != b:
                    assert cross(a, b, v) > 0
            used[b, a] += int(exterior)
            used[a, b] += int(not exterior)
        return sum(cross(J[0], b, c) for b, c in zip(J[1:], J[2:]))

    assert check(outer, True) == sum(check(J, False) for J in H.values() if J != outer)
    assert all(used[a, b] == used[b, a] == 1 for a, b in E)
    return {i: (x / 10**7, y / 10**7) for i, (x, y) in enumerate(A)}


def draw(V, E, H):
    A = layout(V, E, H)

    def point(p):
        return "(%.8f,%.8f)" % p

    edges = []
    colors = {
        3: "ice",
        4: "tealhi!32",
        5: "tealhi!67",
        6: "deep!38",
        8: "sand",
        16: "warmhi",
        20: "bluehi",
    }
    for F in H.values():
        if len(F) == 28:
            continue
        edges.append(
            r"\path[fill="
            + colors[len(F)]
            + ",draw=ink,line width=.5pt,line join=round] "
            + " -- ".join(point(A[j]) for j in F)
            + " -- cycle;"
        )
    for v in sorted(A):
        edges.append(r"\fill[ink] " + point(A[v]) + " circle[radius=.26pt];")
    return "\n".join(edges)


if __name__ == "__main__":
    _, _, V, E, H = compute((9, 44, 45), 259)
    Path("net.tex").write_text(draw(V, E, H) + "\n")

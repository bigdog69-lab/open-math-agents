"""Draw the audited control cell. Rounding affects only the illustration."""

from example import compute, dot, cross
from math import sqrt
from pathlib import Path


def unit(a):
    L = sqrt(dot(a, a))
    return tuple(x / L for x in a)


def draw(V, H, view, up):
    z = unit(view)
    x = unit(cross(up, z))
    y = cross(z, x)
    A = [(dot(x, p) / p[3], dot(y, p) / p[3]) for p in V]
    u, v = [min(t) for t in zip(*A)]
    a, b = [max(t) for t in zip(*A)]
    factor = min(7.02 / (a - u), 4.05 / (b - v))
    A = [((i - (a + u) / 2) * factor, (j - (b + v) / 2) * factor) for i, j in A]
    faces = []
    for t, L in H.items():
        if dot(t, z) <= 0:
            continue
        # Colour the three largest faces by their number of edges.
        shade = int(20 + 49 * dot(unit(t), z))
        c = {28: "tealhi", 20: "bluehi", 16: "warmhi"}.get(
            len(L), "deep!" + str(shade) + "!ice"
        )
        faces.append(
            r"\path[fill="
            + c
            + ",draw=ink,thin,line join=round] "
            + " -- ".join("(%0.5f,%0.5f)" % A[i] for i in L)
            + " -- cycle;"
        )
    used = sorted({i for t, L in H.items() if dot(t, z) > 0 for i in L})
    faces.extend(r"\fill[ink] (%0.5f,%0.5f) circle[radius=.85pt];" % A[i] for i in used)
    assert len(faces)
    return "\n".join(faces)


def main():
    _, _, V, _, H = compute((9, 44, 45), 259)
    angles = [((5, -3, -2), (-1, 0, 1)), ((-5, 3, 2), (-1, 0, 1))]
    for k, (v, h) in enumerate(angles):
        text = draw(V, H, v, h)
        Path("cell" + str(k + 1) + ".tex").write_text(text + "\n")


if __name__ == "__main__":
    main()

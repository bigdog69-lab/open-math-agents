"""Check the planar hull notation independently of the signed-mask algorithm."""

from fractions import Fraction
from itertools import combinations
from verify import need


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def covers(u, v, w):
    # w is a nonnegative combination of u and v.
    d = det(u, v)
    return d != 0 and det(w, v) * d >= 0 and det(u, w) * d >= 0


def check_hulls(row):
    need(row["dimension"] == 2 and row["kind"] == "closed", "expected a planar model")
    for V, rows in zip(row["hulls"], row["regions"], strict=True):
        given = {tuple(map(Fraction, p)) for p in V}
        need(len(given) >= 2, "need a segment or polygon")
        # These four conical combinations of input rows imply a bounding box.
        for w in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
            need(
                any(covers(u, v, w) for u, v in combinations(rows, 2)),
                "could not bound coordinate",
            )

        # Every vertex of a bounded nonempty planar polyhedron has two
        # linearly independent tight rows, even when the set is a segment.
        def feasible(p):
            x, y = p
            return all(a * x + b * y <= c for a, b, c in rows)

        exact = set()
        for u, v in combinations(rows, 2):
            d = det(u, v)
            if d:
                p = (
                    Fraction(u[2] * v[1] - u[1] * v[2], d),
                    Fraction(u[0] * v[2] - u[2] * v[0], d),
                )
                if feasible(p):
                    exact.add(p)
        need(given == exact, "vertex and inequality lists differ")

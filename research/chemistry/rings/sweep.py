"""Exact certificates for a sweep of a nonacute closed chain.

Only the Python standard library is used. Rationals are integers or strings.
Convention: marks are [x, y, P, Q] as in RingSweep.Frame, not [x, y, p, q].
An optional pair of drawings can specify the marks when A and B are independent.
"""
from fractions import Fraction as F
from itertools import combinations
import argparse
import json
import sys


def rational(x):
    if type(x) not in (int, str, F):
        raise ValueError("use an integer or a quoted fraction, never a float")
    return F(x)


def vector(v, count):
    if not isinstance(v, (tuple, list)) or len(v) != count:
        raise ValueError(f"expected a vector of length {count}")
    return tuple(map(rational, v))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def cross(x, y):
    return x[0] * y[1] - x[1] * y[0]


def point(v, edge, t):
    return tuple(a + t * (b - a) for a, b in
                 zip(v[edge], v[(edge + 1) % len(v)], strict=True))


def params(v, i, j):
    """Each difference at edge parameters u,v has the form a*u+b*v+c."""
    return list(zip(sub(v[(i + 1) % len(v)], v[i]),
                    sub(v[j], v[(j + 1) % len(v)]), sub(v[i], v[j]), strict=True))


def at(f, z):
    a, b, c = f
    return a * z[0] + b * z[1] + c


def neg(f):
    return tuple(-x for x in f)


BOX = [(F(1), F(0), F(0)), (F(-1), F(0), F(1)),
       (F(0), F(1), F(0)), (F(0), F(-1), F(1))]


def vertices(equal, nonneg=()):
    """Vertices of a closed polytope in the parameter square, including flats."""
    bounds = BOX + list(nonneg)
    # Using the highest available rank of the equalities is just an optimization.
    eq = [(a, b, c) for a, b, c in equal if a or b]
    if any(c and not (a or b) for a, b, c in equal):
        return
    if not eq:
        pairs = combinations(bounds, 2)
    elif len(eq) == 2 and cross(*eq):
        pairs = [eq]
    else:
        pairs = [(eq[0], side) for side in bounds]
    for f, g in pairs:
        d = cross(f, g)
        if not d:
            continue
        # Solve the two active boundary equations exactly.
        z = ((f[1] * g[2] - f[2] * g[1]) / d,
             (f[2] * g[0] - f[0] * g[2]) / d)
        if all(at(e, z) == 0 for e in eq) and all(at(h, z) >= 0 for h in bounds):
            yield z


def reversal(rows):
    x, y, p, q = rows
    for f, g in ((p, neg(q)), (neg(p), q)):
        # Maxima of both nonnegative functions must be positive. Their
        # maximizers may be different, so return the midpoint of witnesses.
        u = v = None
        for z in vertices([x, y], [f, g]):
            if at(f, z) > 0:
                u = z
            if at(g, z) > 0:
                v = z
            if u is not None and v is not None:
                a = ((u[0] + v[0]) / 2, (u[1] + v[1]) / 2)
                b, c = at(p, a), at(q, a)
                assert b * c < 0
                return a[0], a[1], b / (b - c)
    return None


def independent_marks(A, B, start, end):
    det = cross(A, B)
    if not det:
        raise ValueError("parallel A and B require explicit marks")
    tags = []
    for v, w in zip(start, end, strict=True):
        z = sub(v, w)
        p, q = cross(z, B) / det, cross(z, A) / det
        tags.append((v[0] - p * A[0], v[1] - p * A[1], p * dot(A, A), q * dot(B, B)))
    return tags


def decode(data):
    if not isinstance(data, dict) or set(data) - {"A", "B", "marks", "start", "end"}:
        raise ValueError("expected keys A, B and marks or start and end")
    A, B = (vector(data[k], 2) for k in ("A", "B"))
    L, R = dot(A, A), dot(B, B)
    if not L or not R or A == B:
        raise ValueError("A and B must be distinct and nonzero")
    raw = ("start" in data or "end" in data)
    if raw:
        start, end = ([vector(v, 2) for v in data[k]] for k in ("start", "end"))
    if "marks" in data:
        m = [vector(v, 4) for v in data["marks"]]
    elif raw:
        m = independent_marks(A, B, start, end)
    else:
        raise ValueError("missing marks or pair of drawings")
    if len(m) < 3:
        raise ValueError("at least three marks are required")
    v = [(x + p * A[0] / L, y + p * A[1] / L) for x, y, p, q in m]
    w = [(x + q * B[0] / R, y + q * B[1] / R) for x, y, p, q in m]
    if raw and (start != v or end != w):
        raise ValueError("marks disagree with supplied endpoints")
    return A, B, m, v, w


def nonneighbors(n):
    for i in range(n):
        for j in range(i + 2, n):
            if (i, j) != (0, n - 1):
                yield i, j


def endpoints(v, w):
    n = len(v)
    if n != len(w) or n < 3:
        raise ValueError("drawings must have the same number of vertices, at least three")
    for i in range(n):
        a, b = sub(v[i - 1], v[i]), sub(v[(i + 1) % n], v[i])
        if not dot(a, a) or dot(a, b) > 0:
            raise ValueError(f"zero edge or acute angle at {i}")
        for j in ((i + 1) % n, (i + 2) % n):
            e, f = sub(v[i], v[j]), sub(w[i], w[j])
            if dot(e, e) != dot(f, f):
                raise ValueError(f"bar {i},{j} has unequal endpoint lengths")
    # The same adjacent dot products hold in both drawings by the cosine law.
    # Nonacute angles and nonzero bars guarantee proper adjacent intersections.
    for name, drawing in [("start", v), ("end", w)]:
        for i, j in nonneighbors(n):
            if next(vertices(params(drawing, i, j)), None) is not None:
                raise ValueError(f"{name} edges {i} and {j} intersect")


def validate(A, B, m, v, w):
    endpoints(v, w)
    n = len(m)
    for i in range(n):
        for j in ((i + 1) % n, (i + 2) % n):
            x, y, p, q = sub(m[i], m[j])
            if p != q and p + 2 * dot((x, y), A) != q + 2 * dot((x, y), B):
                raise ValueError(f"bar {i},{j} fails the midpoint test")


def check(data):
    return check_decoded(*decode(data))


def check_decoded(A, B, m, v, w):
    validate(A, B, m, v, w)
    n = len(m)
    for i, j in nonneighbors(n):
        r = reversal(params(m, i, j))
        if r is not None:
            u, z, t = r
            x, y, p, q = sub(point(m, i, u), point(m, j, z))
            assert x == y == 0 and (1 - t) * p + t * q == 0 and 0 < t < 1
            return dict(status="collision", edges=[i, j], fractions=[u, z], time=t)
    return dict(status="joined", vertices=n, pairs=n * (n - 3) // 2)


def octagon(s=F(3, 5), c=F(4, 5), k=F(2)):
    s, c, k = map(rational, (s, c, k))
    if s <= 0 or c <= 0 or s * s + c * c != 1 or k <= 1:
        raise ValueError("require s,c > 0, s^2+c^2 = 1 and k > 1")

    def draw(a):
        return [[c, 0], [0, 0], [0, c], [a, c], [k*a, k*c],
                [k*(a+c), k*(c-a)], [k*c, -k*a], [c, -a]]

    return dict(A=[s-1, c], B=[-1-s, c], start=draw(s), end=draw(-s))


def stepped(fold):
    """Two choices of marks for the same two noncongruent flat rings."""
    v = [(0, 0), (1, 0), (1, -1), (3, -1), (3, 0), (6, 0),
         (6, 2), (4, 2), (4, 4), (-2, 4), (-2, 2), (0, 2)]
    w = [(x, abs(y)) for x, y in v]
    marks = []
    for (x, y), (_, z) in zip(v, w, strict=True):
        h = min(abs(y), 4 - y) if y >= 0 and fold else F(y + z, 2)
        marks.append([x, h, y-h, h-z])
    return dict(A=[0, 1], B=[0, -1], marks=marks, start=v, end=w)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("path", help="certificate JSON or - for stdin")
    args = ap.parse_args()
    try:
        if args.path == "-":
            data = json.load(sys.stdin)
        else:
            with open(args.path, encoding="utf-8") as f:
                data = json.load(f)
        result = check(data)
    except (OSError, KeyError, ValueError, ZeroDivisionError, TypeError) as exc:
        print(json.dumps(dict(status="invalid", reason=str(exc))))
        return 2
    print(json.dumps(result, default=str))
    return 0 if result["status"] == "joined" else 1


if __name__ == "__main__":
    sys.exit(main())

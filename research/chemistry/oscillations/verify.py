"""Independent integer checks for the seven-reaction limit-cycle certificate.

Run with Python 3.9 or later. All vertices use one positive denominator.
The proof connecting these strict inequalities to cycles is in paper.pdf.
"""
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Run without -O so all checks execute.")


def load(path):
    doc = json.loads(path.read_text())
    assert doc["species"] == ["X", "Y"]
    assert len(doc["reactions"]) == 7
    coeff = {}
    for item in doc["reactions"]:
        a, b = tuple(item["source"]), tuple(item["target"])
        k = item["rate"]
        assert type(k) is int and k > 0
        assert len(a) == len(b) == 2 and a != b
        assert all(type(n) is int and n >= 0 for n in a+b)
        assert sum(a) <= 2 and sum(b) <= 3
        v = coeff.setdefault(a, [0, 0])
        for i in range(2):
            v[i] += k*(b[i]-a[i])
    assert coeff == {(0, 0): [38, 0], (1, 0): [-67, 0], (2, 0): [225, 192],
                     (1, 1): [-320, -320], (0, 2): [124, 128]}
    D = doc["denominator"]
    assert type(D) is int and D > 0
    print("Seven valid reactions. Velocity coefficients", coeff)
    return doc["annuli"], D


def sub(u, v):
    return (u[0]-v[0], u[1]-v[1])


def add(u, v):
    return (u[0]+v[0], u[1]+v[1])


def det(u, v):
    return u[0]*v[1]-u[1]*v[0]


def field(p, D):
    # D^2 F(p/D). At D=0 this formula gives the homogeneous quadratic part.
    x, y = p
    return (38*D*D-67*x*D+225*x*x-320*x*y+124*y*y,
            192*x*x-320*x*y+128*y*y)


def check_polygon(vertices, C, D, time_sign, inner, contained=()):
    assert len(vertices) >= 3
    V = [tuple(p) for p in vertices]
    assert len(set(V)) == len(V)
    for p in V:
        assert len(p) == 2 and all(type(n) is int and n > 0 for n in p)
    # Every directed edge strictly supports its own endpoints, and
    # the entire polygon lies in the closed left half-plane.
    edge_min = angle_min = None
    for i, P in enumerate(V):
        Q = V[(i+1) % len(V)]
        E = sub(Q, P)
        assert det(E, sub(C, P)) > 0
        for R in V:
            if R != P and R != Q:
                assert det(E, sub(R, P)) > 0
        for R in contained:
            assert det(E, sub(R, P)) > 0

        # F((1-t)P+tQ), scaled by D^2, has coefficient vectors A,B,Z
        # in the basis (1-t)^2, t(1-t), t^2. No factor 2 in the middle.
        A, Z = field(P, D), field(Q, D)
        B = sub(add(A, Z), field(E, 0))
        orientation = time_sign * (-1 if inner else 1)
        values = [orientation*det(E, v) for v in (A, B, Z)]
        assert min(values) > 0
        edge_min = min(values) if edge_min is None else min(edge_min, *values)

        if inner:
            continue
        # Negative angular velocity throughout the punctured outer polygon.
        # For each edge ray W the sign to check is affine in the fraction
        # of the distance from C to the edge, after dividing out its square.
        U, V2 = sub(P, C), sub(Q, C)
        J1, J2 = sub(A, field(U, 0)), sub(Z, field(V2, 0))
        for v, w, z in [(J1, add(J1, J2), J2), (A, B, Z)]:
            terms = (det(U, v), det(U, w)+det(V2, v),
                     det(U, z)+det(V2, w), det(V2, z))
            signs = [-time_sign*t for t in terms]
            assert min(signs) > 0
            angle_min = min(signs) if angle_min is None else min(angle_min, *signs)
    return edge_min, angle_min


def verify(path):
    bands, D = load(path)
    assert len(bands) == 2
    for i, band in enumerate(bands):
        x, y = band["center"]
        assert type(x) is int and type(y) is int
        assert (x, y) == [(1, 1), (2, 3)][i]
        C = (x*D, y*D)
        assert field(C, D) == (0, 0)
        sign = band["time_direction"]
        assert type(sign) is int and sign == [-1, 1][i]
        inner, outer = band["inner"], band["outer"]
        a, _ = check_polygon(inner, C, D, sign, True)
        b, c = check_polygon(outer, C, D, sign, False, inner)
        assert all((2*Y-3*D)*sign > 0 for X, Y in outer)
        print("Center", (x, y), "time sign", sign, "edges", len(inner), len(outer))
        print("  smallest signed edge coefficients", a, b)
        print("  smallest signed angular coefficient", c)
    print("PASS. Two disjoint strictly nested pairs. Strict trapping and rotation.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("answer.json"))

"""Second check of trapping and exclusion of equilibria, directly from the arrows.

Uses exact minima of quadratics and a radial decomposition instead of a convex
hull or Bernstein coefficient signs. Requires Python 3.9+. No external modules.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def diff(P, A):
    return P[0]-A[0], P[1]-A[1]


def wedge(U, V):
    return U[0]*V[1]-U[1]*V[0]


def closed(loop):
    return zip(loop, loop[1:]+loop[:1])


def verify(filename):
    record = json.loads(filename.read_text())
    assert record['species'] == ['X', 'Y']
    arrows = []
    for r in record['reactions']:
        a, b = r['source']
        c, d = r['target']
        k = r['rate']
        assert all(type(j) is int and j >= 0 for j in [a,b,c,d,k])
        assert k and a+b <= 2 and c+d <= 3 and (a,b) != (c,d)
        arrows.append((a,b,k*(c-a),k*(d-b)))
    assert len(arrows) == 7

    def field(P):
        x, y = P
        i = j = 0
        for a, b, h, k in arrows:
            v = (x**a)*(y**b)
            i += v*h
            j += v*k
        return i, j

    # These integer evaluations determine a polynomial of total degree <= 2.
    for x, y in [(0,0), (1,0), (2,0), (0,1), (0,2), (1,1)]:
        assert field((x, y)) == (38-67*x+225*x*x-320*x*y+124*y*y,
                                  64*(x-y)*(3*x-2*y))
    for x in (0, 1, 2):
        assert field((x, x))[0] == (x-1)*(29*x-38)
        assert field((x, Q(3*x, 2)))[0] == (x-2)*(24*x-19)
    # All equilibria must lie on one of the two lines just tested.
    assert Q(19, 24) < Q(4, 5) and Q(38, 29) > Q(13, 10)
    assert Q(19, 16) < Q(3, 2) and Q(38, 29) < Q(3, 2)

    D = record['denominator']
    assert type(D) is int and D > 0 and len(record['annuli']) == 2
    for j, entry in enumerate(record['annuli']):
        C = [(1, 1), (2, 3)][j]
        direction = [-1, 1][j]
        assert entry['center'] == list(C) and entry['time_direction'] == direction
        assert field(C) == (0, 0)
        loops = []
        for key, inward in [('inner', -1), ('outer', 1)]:
            loop = []
            for x, y in entry[key]:
                assert type(x) is int and type(y) is int
                assert 0 < x and 0 < y
                point = (Q(x,D), Q(y,D))
                if j == 0:
                    assert Q(4,5) < point[0] < Q(13,10) and point[1] < Q(3,2)
                else:
                    assert point[1] > Q(3,2)
                loop.append(point)
            assert len(loop) >= 3
            turns = 0
            for P, R in closed(loop):
                U, V = diff(P, C), diff(R, C)
                assert wedge(U, V) > 0
                turns += int(U[1] <= 0 < V[1])
                E = diff(R, P)

                def signed(T):
                    return inward*direction*wedge(E, field(T))

                c = signed(P)
                end = signed(R)
                assert c > 0 and end > 0
                mid = signed(((P[0]+R[0])/2, (P[1]+R[1])/2))
                a = 2*(end+c-2*mid)
                b = end-c-a
                if a > 0 and -2*a < b < 0:
                    assert 4*a*c-b*b > 0
            assert turns == 1
            loops.append(loop)
        assert len(loops[0]) == len(loops[1])
        for L, R in zip(*loops):
            U, V = diff(L, C), diff(R, C)
            assert wedge(U, V) == 0
            assert sum(a*b for a,b in zip(U,V)) > sum(a*a for a in U)
        print(C, len(loops[0]), "sectors, two simple nested loops, strict flow, no annular zero.")
    print("PASS. Both annuli checked directly with rational arithmetic.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('answer.json'))

"""Verify a polyhedral FCC cell with integer arithmetic. Run from this folder.

The note proves that the checked inequalities give a periodic partition and
protect the inscribed ball. Vertices have coordinates (X,Y,Z)/Q. Each band
between successive polygonal arcs is triangulated along the diagonal in Section 4.
"""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit("Enable Python assertions.")


def verify(path):
    data = json.loads(path.read_text(encoding="ascii"))
    Q, n, m, rows = (data[k] for k in ("unit", "n", "m", "xy"))
    assert all(type(v) is int and v>0 for v in (Q,n,m))
    assert Q%2 == 0 and len(rows)==n+1
    vertices = []
    for i,row in enumerate(rows):
        assert len(row)==m+1
        arc = []
        for j,(x,y) in enumerate(row):
            assert type(x) is type(y) is int
            assert 0<y<=Q//2 and y*j % m == 0
            assert (x==0 if i==0 else 0<x<=y)
            if i==0:
                assert 100*y<11*Q
            if i==n:
                assert x==y==Q//2
            if i>0:
                assert vertices[i-1][j][1]<y
            arc.append((x,y,y*j//m))
        vertices.append(arc)

    def triangle(A,B,C):
        # Signed projected double area and the other two components.
        dx,dy,dz = (b-a for a,b in zip(A,B))
        ex,ey,ez = (c-a for a,c in zip(A,C))
        nx,ny,nz = dy*ez-dz*ey, dz*ex-dx*ez, dx*ey-dy*ex
        assert nx>0
        # A tangent plane under 2*(1/2-y)^2+z^2. It is affine, so
        # checking it at the vertices proves the estimate throughout.
        l = min(Q//2-y for x,y,z in (A,B,C))
        r = min(z for x,y,z in (A,B,C))
        for x,y,z in (A,B,C):
            assert Q*(y-x) <= 2*l*(Q-2*y-l)+r*(2*z-r)
        return nx*nx+ny*ny+nz*nz

    # All area accumulators are in units of Q^(-2). Enclose every radical.
    scale = 10**26
    facet = Fraction(4*sum(a[1]*b[1] for a,b in zip(vertices[0],vertices[0][1:])),m)
    planes = 0
    lower = 0
    count = 0
    for P,S in zip(vertices,vertices[1:]):
        planes += 4*(P[m][0]+S[m][0])*(S[m][1]-P[m][1])
        for j in range(m):
            a,b,c,d = P[j],S[j],S[j+1],P[j+1]
            for norm2 in (triangle(a,b,d),triangle(b,c,d)):
                lower += 8*isqrt(scale**2*norm2)
                count += 1
    assert count==2*m*n
    lower += isqrt(2*scale**2)*planes+scale*facet
    upper = lower+8*count+planes
    # Two cell faces per interface. Physical lengths are scaled by sqrt(2).
    lo,hi = [Fraction(4*t,Q*Q*scale) for t in (lower,upper)]
    assert lo < hi and hi-lo < Fraction(1,10**21)
    k = 10**16
    a,b = lo*k//1, -(-hi*k//1)
    def show(u):
        return f"{u//k}.{u%k:016d}"
    print(f"{count} triangles per sector, grid {n} by {m}")
    print(f"Area lies in [{show(a)}, {show(b)}].")
    return lo,hi


if __name__=="__main__":
    lower,upper = verify(Path("surface.json"))
    assert Fraction("16.9583564675285609") < lower < upper < Fraction("16.9583564675285610")
    assert upper < Fraction("16.95835647")
    print("PASS  FCC upper bound below 16.95835647")
    # pi > 3.1415926. The two strict inequalities use this lower bound.
    q=Fraction("16.95835647")
    v=Fraction("6.566735")
    assert q**3 < 36*Fraction("3.1415926")*v**2
    assert v**2 < 12*Fraction("2.219648")**2-16
    print("PASS  volume threshold 6.566735 and reduced length threshold 2.219648")

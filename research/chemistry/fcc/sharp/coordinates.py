"""Small independent coordinate checks of both counts, in exact integer units.

Distances are measured after multiplication by 3 sqrt(2). Hence pairs at
squared distance 18 are contacts. This script uses only the standard library.
The large-population conclusions are proved separately in Lean.
"""
from itertools import product
from math import isqrt


def neighbors():
    close, unit = [], []
    for d in product(range(-4, 5), repeat=3):
        n = sum(x*x for x in d)
        if not 0 < n <= 18 or d < (0, 0, 0):
            continue
        (unit if n == 18 else close).append(d)
    return close, unit


CLOSE, UNIT = neighbors()


def regular(m):
    # Integer permutohedron, in a sum slice with 4 coordinates.
    for t, i, j in product(range(3*m+1), repeat=3):
        h = 6*m-t-i-j
        if 0 <= h <= 3*m and all(m <= u+v <= 5*m for u, v in ((t,i),(t,j),(i,j))):
            yield 3*(t+i), 3*(t+j), 3*(i+j)


def twin(m):
    # Reflection in the plane t=a. Formula uses scaled physical coordinates.
    assert m % 2 == 1
    a = (3*m-1)//2
    for t in range(a+1):
        lo = max(m-t,0)
        for i,j in product(range(lo,3*m+1),repeat=2):
            if not lo <= 6*m-t-i-j <= 3*m:
                continue
            x, y, z = 3*(t+i), 3*(t+j), 3*(i+j)
            yield x, y, z
            if t < a:
                d = 4*(a-t)
                yield x+d, y+d, z-d


def extra(m,q):
    w = isqrt(q)
    assert 4*(w+1) <= m
    points = list(product(range(1,w+1),repeat=2))
    points += [(w+1,j) for j in range(1,w+2)]
    points += [(i,w+1) for i in range(1,w+1)]
    for i,j in points[:q]:
        yield 3*(2*m+i-1), 3*(2*m+j-1), 3*(4*m+i+j)


def count(points):
    s = set(points)
    assert len(s) == len(points)
    # Check minimum spacing as well as the number of pairs. Bucket side 5.
    boxes = {}
    edges = 0
    shifts = tuple(product((-1,0,1), repeat=3))
    for x,y,z in s:
        a,b,c = x//5,y//5,z//5
        for i,j,k in shifts:
            for u,v,w in boxes.get((a+i,b+j,c+k),()):
                d = (x-u)**2+(y-v)**2+(z-w)**2
                assert d >= 18
                edges += d == 18
        boxes.setdefault((a,b,c),[]).append((x,y,z))
    return edges


def check():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("scale   regular sites   contacts   twin sites   contacts")
    for m in range(1,10):
        n = 16*m**3+15*m*m+6*m+1
        d = 48*m*m+30*m+6
        a = list(regular(m))
        assert len(a) == n
        e = count(a)
        assert e == 6*n-d
        more = ""
        if m % 2:
            b = list(twin(m))
            t = n-3*(3*m+1)**2//4
            assert len(b) == t
            f = count(b)
            assert f == 6*t-d+9*(3*m+1)//2
            more = f"{t:13d} {f:10d}"
        print(f"{m:5d} {n:15d} {e:10d}"+more)
    m = 25
    w = m//4-1
    b = set(twin(m))
    for q in range((w+1)**2):
        p = list(extra(m,q))
        assert len(p) == q and not b.intersection(p)
        inside = count(p)
        crossing = 0
        for x,y,z in p:
            for sign in (1,-1):
                for i,j,k in CLOSE:
                    assert (x+sign*i,y+sign*j,z+sign*k) not in b
                for i,j,k in UNIT:
                    crossing += (x+sign*i,y+sign*j,z+sign*k) in b
        assert crossing == 3*q
        assert inside >= 3*max(isqrt(q)-2,0)**2
        assert 6*q-inside-crossing <= 18*(isqrt(q)+1)
    print(f"Verified face extensions m={m} with 0 through {(w+1)**2-1} added sites.")
    print("PASS")


if __name__ == "__main__":
    check()

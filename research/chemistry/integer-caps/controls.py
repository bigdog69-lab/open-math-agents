"""Regression checks. The proof does not use these examples."""
from functools import cmp_to_key
from itertools import combinations,product
from math import isqrt
from replay import verify, require, RADIAL, FULL, bound, UNIT, gap, single


def order(a,b):
    # Sort rays by azimuth. Positive rescaling of one common coordinate
    # preserves cyclic order, so square roots in the projections may be dropped.
    x,y = a[0]
    u,v = b[0]
    l, r = y<0 or (y==0 and x<0), v<0 or (v==0 and u<0)
    return (l>r)-(l<r) if l!=r else y*u-x*v


def control(code):
    # Verify that no positive cycle exists in the test configuration,
    # using simultaneous longest-path relaxation with integer gap bounds.
    bands = [item[1] for item in sorted(code,key=cmp_to_key(order))]
    n = len(code)
    d = [0]*n
    for k in range(n):
        v = d.copy()
        for i,j in product(range(n),repeat=2):
            if i!=j:
                bound = gap(bands[i],bands[j])-FULL*(j<i)
                v[j] = max(v[j],d[i]+bound)
        if d==v:
            return
        d = v
    raise ValueError("a known code was wrongly excluded")


def positive():
    s = RADIAL
    # The twelve FCC directions, divided by sqrt(2).
    pts = [p for p in product(range(-1,2),repeat=3) if sum(t*t for t in p)==2]
    require(len(pts)==12)
    for p,q in combinations(pts,2):
        require(sum(a*b for a,b in zip(p,q))<=1)
    # In H1 take e=(1,1,0)/sqrt(2). Exactly four remaining points have
    # e-dot greater than 1/8. They fit when four exceptions are allowed.
    first,second = [],[]
    for x,y,z in pts:
        if x+y!=2:
            r = {-2:0,-1:isqrt(s*s//3),0:s,1:isqrt(3*s*s)}[x+y]
            ray = (x-y,z) if x+y!=-2 else (1,0)
            first.append((ray,(r,r+1)))
        # In H2 take the hole in direction (0,0,1). Enlarge the cap to
        # stereographic parameter 1+sqrt(2), where the example fits.
        r = {-1:isqrt(2*s*s)-s,0:s,1:isqrt(2*s*s)+s}[z]
        second.append(((x,y),(r,r+1)))
    require(len(first)==11 and sum(r>1162 for _,(r,_) in first)==4)
    require(len(second)==12 and max(h for _,(_,h) in second)==2473)
    control(first)
    control(second)
    require(single(s,s)*6<=FULL and single(s,s)*7>FULL)
    require(single(0,0)==FULL and single(0,s)==0)
    for p,q in [(0,0),(0,s),(s//2,s),(s,s),(s,2*s),(2*s,2*s)]:
        from replay import allowed
        k = single(p,q)
        for i in range(FULL//2+1):
            require((i>=k)==allowed(p,q,i))
    print("FCC configurations passed both relaxed tests. Equator and pole controls passed.")


def negative():
    # Independently invalid traces. Empty, wrong edge, unjustified
    # two-cycle and invalid command.
    for data in (b"",bytes([34,0,0]),bytes([255,34,0,1,34,0,1]),bytes([44])):
        try:
            verify(1,data)
        except ValueError:
            continue
        raise ValueError("invalid trace accepted")
    # An alleged contradiction at an equatorial pair must also fail.
    require(2*gap((RADIAL,RADIAL),(RADIAL,RADIAL))<FULL)
    print("Invalid traces rejected.")


if __name__ == "__main__":
    positive()
    negative()

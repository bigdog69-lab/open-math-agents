"""Direct enumeration of all tightened pairs in (9) for small sizes."""
from joint import joint, verify
from layers import solve

def check(limit):
    rectangles = comparisons = geometries = 0
    for p in range(1,limit+1):
        # Complete enumeration. Since e>=0, i+j cannot exceed 3p.
        choices = [(i,j) for i in range(3*p+1)
                   for j in range(3*p+1-i)
                   if j<=2*i and i+3<=2*j
                   and 12*p + 3*(i+1-j)**2 <= (i+j)**2+3]
        for q in range(3*p+1):
            rectangles += 1
            permitted = [-1]*(3*p+2)
            for i,j in choices:
                e = 3*p-i-j
                r = min(3*q,3*p,2*q+p-i,q+2*p-j)
                permitted[e] = max(permitted[e],r)
            for e in reversed(range(3*p+1)):
                permitted[e] = max(permitted[e],permitted[e+1])
            assert max(e+r for e,r in enumerate(permitted) if r>=0)==solve(p,q).score
            for e,r in enumerate(permitted):
                assert joint(p,q,e,r+1) is None
                comparisons += 1
                if r>=0:
                    c=joint(p,q,e,r)
                    assert c is not None
                    comparisons += 1
                    if p<=9 or (47*p+73*q+e)%233 == 0:
                        verify(c,e,r)
                        geometries += 1
    print("Exhaustive size pairs for 1 <= p <=",limit,"and 0 <= q <= 3p:",rectangles)
    print("Feasibility checks at each frontier and beyond:",comparisons)
    print("Constructions verified by all pairwise distances:",geometries)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check(48)
    for e,r in [(19,17),(19,18),(18,18)]:
        print("p=10 q=6 e=%d r=%d feasible=%s" % (e,r,joint(10,6,e,r) is not None))
    for p in (10**40,10**100,10**200):
        assert joint(p,0,0,0) is not None
        assert joint(p,p,3*p,1) is None
    print("Large integer checks passed.")


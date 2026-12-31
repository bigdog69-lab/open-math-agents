"""All possible directions of short periodic pieces, calculated over Z."""
from itertools import accumulate,product
from fractions import Fraction
from examples import D

def check(r):
    rows=[set() for _ in range(r)]
    for b in product(range(-1,4),repeat=r):
        if sum(b)!=0: continue
        w=list(accumulate(b))
        k,m=divmod(sum(w),r)
        x,y=map(sum,zip(*(D[(u-k)%6] for u in w)))
        assert x>=0 and y>=0 and x+y>0
        rows[m].add((x,y))
    slopes=[{Fraction(y,x+y) for x,y in row} for row in rows]
    bounds=[(min(s),max(s)) for s in slopes]+[(1,1)]
    assert all(a[1]<=b[0] for a,b in zip(bounds,bounds[1:]))
    # Endpoints 0 and 1 both belong to the same orbit under one step.
    # Count residue classes giving a direction parallel to each ray.
    ties=max(sum(x in s for s in slopes) for x in set.union(*slopes))
    seam=sum(0 in s for s in slopes)+sum(1 in s for s in slopes)
    mult=max(ties,seam)
    assert mult<=(1 if r<=4 else 3)
    print(r,"parallel multiplicity",2*mult,"rows",list(map(sorted,rows)))
if __name__=="__main__":
    for r in range(1,6): check(r)

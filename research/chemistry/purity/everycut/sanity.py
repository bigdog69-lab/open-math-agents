"""Check the sign convention on small Slater determinants."""
from search import rotation
import verify as v
import numpy as np
import math
from math import sqrt, factorial as fac
from functools import lru_cache
import itertools
@lru_cache(maxsize=None)
def slater(n,D):
    # Expand det(X)^n, grouping the six permutations by multiplicity.
    a,b,c,d,e,f,g,h,i=D
    value=0
    for q in range(min(a,e,i)+1):
        orders=[q,a-q,e-q,i-q,b-i+q,d-i+q]
        if min(orders)<0: continue
        assert sum(orders)==n
        value+=(-1)**sum(orders[1:4])*(fac(n)//math.prod(fac(j) for j in orders))
    return value/sqrt(fac(n)**3//math.prod(fac(r)for r in D))
def check(n):
    worst=0.
    for t in range(n+1):
        m=n-t
        for x,z in itertools.combinations_with_replacement(range(1+t//2),2):
            q=m+x
            ks=[v.coord(n,t,x,z,u) for u in range(q+1)]
            R=rotation(n+m,q,m+z)
            y=R@np.array([s*slater(n,d) for d,s in ks])
            y[m]-=sqrt((n+1)/(t+1))
            worst=max(worst,max(abs(y)))
            assert worst<1.e-11,(n,t,x,z,y)
    print("Slater",n,worst,flush=True)
for n in range(2,19): check(n)

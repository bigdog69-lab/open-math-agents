"""Exact contact counts in a family of mixed-orientation planar patches.

This stress test is illustrative. The proof in the paper handles all sizes.
Distances are exact in triangular integer coordinates divided by 21.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from random import Random
from math import isqrt
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from layers import solve

D = 21
U, R = D**2, D**2//3
def norm(x,y):
    return x*x+x*y+y*y

def sq(a,b):
    return norm(a[0]-b[0],a[1]-b[1])

def advance(p,x):
    return p[0]+x[0],p[1]+x[1]

def vectors(t):
    return sorted((i,j) for i in range(-2*D,2*D+1) for j in range(-2*D,2*D+1)
                  if norm(i,j)==t)

units, offsets = vectors(U), vectors(R)
def valid(x,L,r):
    return all(sq(x,y)>=r for y in L)

def score(P,Q):
    e=sum(sq(a,b)==U for a,b in combinations(P,2))
    d=Counter(sum(sq(a,b)==R for a in P) for b in Q)
    assert not d or max(d)<=3
    s, r = 3*d[3]+d[2], 3*d[3]+2*d[2]+d[1]
    p, q=len(P),len(Q)
    k=min(3*p-e,3*p-s)
    f,g=p-d[3],2*p-2*d[3]-d[2]
    assert k<=f+g and k<=3*f and k+3<=3*g
    for h,X in [(3*p-e,2*f+1),(3*p-s,2*f+1),(k,2*g-1)]:
        assert 12*p+3*max(0,h-X)**2<=h*h+3
    assert e+r<=bound(p,q)
    return e+r==bound(p,q), s>e, s<e, d[3]>0

@lru_cache(None)
def bound(p,q):
    return solve(p,q).score

def build(rng,m):
    P=[(0,0)]
    Q=[]
    for _ in range(m-1):
        for i in range(40):
            k=rng.randrange(10)
            if k<5:
                a,b,v=P,Q,units
                x=advance(rng.choice(P),rng.choice(v))
            else:
                a,b=(P,Q) if k>=8 and Q else (Q,P)
                x=advance(rng.choice(b),rng.choice(offsets))
            if valid(x,a,U) and valid(x,b,R):
                a.append(x)
                break
    # Add high-valence upper contacts to reach cases near equality.
    spots=Counter(advance(x,v) for x in P for v in offsets)
    order=list(spots)
    rng.shuffle(order)
    for y in sorted(order,key=lambda y:-spots[y]):
        if spots[y]<2:
            break
        if valid(y,P,R) and valid(y,Q,U):
            Q.append(y)
    return P,Q

def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    rng=Random(311147)
    samples=12000
    counts=[0]*4
    for i in range(samples):
        P,Q=build(rng,rng.randrange(2,43))
        for k,v in enumerate(score(P,Q)):
            counts[k]+=v
    print("patches",samples)
    for key,value in zip(["attain lattice bound","more shared than unit edges",
                          "more unit than shared edges","a full triangle"], counts):
        print(key,value)
    print("All three area tests and the comparison passed.")

if __name__=="__main__":
    main()


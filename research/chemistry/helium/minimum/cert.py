"""Verify the two energy/overlap tests for helium using three short trials.

The variable t is 1 / Z. Energies are divided by Z^2. Each row uses a
fixed normalized orbital q=Q/sqrt(pi N) and a rank-one penalty nu.
Endpoint checks suffice since E and g are affine and margin is concave.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

ONE = [(F(1), F(1))]
TWO = [(F(4,5), F(1)), (F(7,5), F(1,2))]
THREE = [(F(8,11), F(1)), (F(37,25), F(59,100)), (F(6), F(-1,500))]

# Each tuple (s, A, B) represents (A/r+B)*exp(-s*r)/sqrt(pi).
def ip(X, Y):
    return sum(4 * (a*c/u + (a*d+b*c)/u**2 + 2*b*d/u**3)
               for (s,a,b), (z,c,d) in product(X,Y) for u in [s+z])

def compress(X):
    terms = defaultdict(lambda:[F(0),F(0)])
    for s,a,b in X:
        terms[s][0]+=a
        terms[s][1]+=b
    return [(s,a,b) for s,(a,b) in terms.items() if a or b]

def calc(Q,t,nu,verbose=True):
    assert 0<=t<=F(1,2) and nu>0 and all(s>0 for s,c in Q)
    e = [(F(1),F(0),F(1))]
    q = [(s,F(0),c) for s,c in Q]
    N = ip(q,q)
    assert N>0
    C = ip(q,e)
    o = C*C/N
    # F q = (h + t J_q) q before dividing the orbital by sqrt(N).
    H = [(s,(s-1)*c,-s*s*c/2) for s,c in Q]
    J = []
    for (s,c),(u,b),(v,d) in product(Q,Q,Q):
        w=u+v
        coeff=8*t*c*b*d/(N*w**3)
        J.extend([(s,coeff,F(0)),(s+w,-coeff,-coeff*w/2)])
    HJ = compress(H+J)
    lam = ip(HJ,q)/N
    E = lam+ip(H,q)/N
    L = lam+nu*o
    g = -F(1,8)-F(3,8)*(1-o)-L
    resid = compress(HJ+[(F(1),F(0),nu*C)]+[(s,F(0),-L*c) for s,c in Q])
    h = ip(resid,resid)/N
    margin=nu*(o-F(491,500)**2)*g-h
    if verbose:
        print("t =", t, "nu =", nu, "terms", len(resid), "lower bounds / 10^9",
              *(int((z*10**9)//1) for z in [-F(143,200)-E,o-F(491,500)**2,g,margin]))
    return E,o,g,h,margin

if __name__=="__main__":
    for Q,nu,ends in [(THREE,F(1,100),[F(1,2)]),
                      (TWO,F(1,12),[F(1,3),F(1,6)]),
                      (ONE,F(1,7),[F(1,7),F(0)])]:
        for t in ends:
            E,o,g,h,m=calc(Q,t,nu)
            assert E<=-F(143,200) and F(491,500)**2<=o<=1 and g>0 and h>=0 and m>0
    print("PASS all integers Z >= 2")

"""Exact finite certificate for the eight-particle Lennard-Jones cut argument.
Only Python's standard library is used. Output is in units of 1/10000.
The analytic reduction to this finite check appears in Eight.md.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as multisets
from math import ceil

D = Q(197, 200)
U = Q(1003,1000)
P0 = Q(15,16)
W = 9
SCALE = 10000

def F(r):
    return (r**6-2)/r**13

def P(d):
    return 2/d**12-1/d**6

def pair_cap(h):
    # Opposite distinguished endpoint to an exterior point at depth h.
    u = 1/(2*D*D*(1+h))**3
    assert 0 < u <= Q(1,4)
    return u/2-u*u

def cross_cap(h,k):
    # Crossing exterior to exterior, using monotonicity above 5/4.
    r = D*(1+h+k)
    return Q(1,10) if r < Q(5,4) else F(r)

def up(x):
    return ceil(SCALE*x)

assert (Q(6,13)**6 * Q(7,26)**7 < Q(1,10)**6)
assert Q(5,4)**6 > Q(26,7)
assert P(D)>Q(6,16)+Q(9,10)
assert U**6 < 2
assert P(U)>P0
assert U*(Q(6,16)+Q(5,10))<P0
assert U*(Q(5,16)+Q(6,10))<P0
assert P(Q(22,25))>Q(16,16)+Q(22,25)*Q(64,10)
assert P(Q(221,250))>Q(16,16)+Q(221,250)*Q(64,10)

z = list(range(W+1))
B = [up(pair_cap(Q(i,W))) for i in z]
T = [up(cross_cap(Q(i,W),0)) for i in range(2*W+1)]
print('B',B)
print('T',T)

def viable(count):
    return [a for a in multisets(z,count)
            if 15*sum(min(i+1,W) for i in a) >= W*(9+count)]

for l,r in [(2,2),(2,3),(2,4),(3,3)]:
    s = 6-l-r
    base = up(Q(s,16)+Q(s*l,10))
    left,right = viable(l),viable(r)
    best = max((base + sum(B[i] for i in a+b) + sum(T[i+j] for i in a for j in b),a,b)
               for a in left for b in right)
    print(f'l={l} r={r} s={s}  cases={len(left)*len(right)}  max={best[0]}/{SCALE}  at {best[1]} {best[2]}')
    assert U*best[0] < SCALE*P0

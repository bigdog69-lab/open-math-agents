from fractions import Fraction as Q
from itertools import product

# Bounds on F(r) = V'(r)/6. F'(r) = (26 - 7 r^6)/r^14.
def F(r):
    return (r**6-2)/r**13

# At the maximum, r^6 = 26/7; checking sixth powers avoids any roots.
assert (Q(6,13)**6 * Q(7,26)**7 < Q(1,10)**6)
a,b,h = Q(131,100), Q(7,5), Q(99,100)
assert a**6 > Q(26,7)
assert F(a) < Q(93,1000)
assert F(b) < Q(7,100)
assert F(h) < -Q(11,10)
assert Q(11,10)*h**13 < 1
# Angular inequalities are separately convex in r,s, hence reduced to corners.
for top,c in [(a,Q(57,100)),(b,Q(1,2))]:
    largest = max((r-s)**2+c*r*s for r,s in product([1,top],repeat=2))
    assert largest<h*h
    print(f'Angular bound c={c}, max corner = {largest}, requires < {h*h}.')
# Worst squared norm of a weighted group of m vectors with one weight <= t.
for m,cap in [(2,Q(186,100)),(3,Q(27,10))]:
    assert m-1 + Q(7,10) <= cap
    for c,t in [(Q(57,100),1),(Q(1,2),Q(93,100))]:
        upper=(m-1+t)**2-c*((m-1)*t+(m-1)*(m-2)//2)
        assert upper<=cap**2
        print(f'Group of {m}, c={c}, squared norm bound {upper}, requires <= {cap**2}.')
assert (3*Q(27,10)+Q(186,100))/10 == Q(249,250) < 1
# Every non-trivial cut on up to seven vertices.
for n in range(2,8):
    for p in range(1,n):
        q=n-p
        assert p*q-1<=11
        assert p*q-1<=9 or sorted((p,q))==[3,4]
# Label 3-by-4 cyclically with the offending pair (0,0).
groups=[[(0,j) for j in [1,2,3]],[(i,0) for i in [1,2]],
        [(1,j) for j in [1,2,3]],[(2,j) for j in [1,2,3]]]
assert sorted(sum(groups,[]))==list(product(range(3),range(4)))[1:]
assert sorted(map(len,groups)) == [2,3,3,3]
assert all(len({i for i,j in g})==1 or len({j for i,j in g})==1 for g in groups)
print('All rational inequalities and cut partitions verified.')

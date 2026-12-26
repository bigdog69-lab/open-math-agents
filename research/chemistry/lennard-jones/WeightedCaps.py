"""Exact arithmetic for force-weighted spherical cap estimates in three dimensions."""
from fractions import Fraction as Q
def F(r):return (r**6-2)/r**13
def P(d):return 2/d**12-1/d**6
k=Q(114,100)
D=Q(865,1000)
U=Q(881,1000)
assert P(D)>Q(19,16)+D*9
assert Q(112,100)**6<2
assert Q(155,100)**6>Q(26,7)
assert F(Q(155,100))<Q(4,100)
assert 1-k/10>Q(941,1000)**2
assert Q(6,13)**6*Q(7,26)**7 < Q(1,10)**6
def box(i):
 a=Q(i,100);b=Q(i+1,100)
 v=F(b) if b**6 <= Q(26,7) else F(a) if a**6>=Q(26,7) else Q(1,10)
 return a,b,v
def test(i,j):
 a,b,f=box(i)
 c,d,g=box(j)
 return max((a-d)**2,(b-c)**2)+2*k*b*d*(f+g)
mx=max((test(i,j),i,j) for i in range(112,155) for j in range(112,155))
print(mx,float(mx[0]),'compared to',float(D**2))
assert mx[0]<D**2
assert Q(82,100)*Q(59,1000)/k > Q(4,100)
b=Q(19,16)+U*(9*Q(59,100)**2+90*Q(82,100)*Q(59,1000))/k
print(float(b),float(P(U)))
assert b<P(U)

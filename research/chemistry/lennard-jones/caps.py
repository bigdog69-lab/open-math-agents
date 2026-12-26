from fractions import Fraction as Q
def F(r):return (r**6-2)/r**13
def P(r):return 2/r**12-1/r**6
D=Q(87,100);U=Q(881,1000)
assert P(D)>Q(18,16)+D*Q(81,10)
assert Q(11,10)**6<2
for r in [Q(11,10),Q(7,5)]:
 for s in [Q(11,10),Q(7,5)]:
  assert (r-s)**2+Q(385,1000)*r*s<=Q(7546,10000)<D*D
assert F(Q(7,5))<Q(7,100)
c=Q(951,1000)
assert 4*(1-c**2)<Q(385,1000)
assert (1-c)/(1+c)>=Q(1,40)
for k in range(19):
 assert Q(12*k-k*(k-1),400)<=Q(105,1000)
b=Q(18,16)+U*(Q(7,100)*81+Q(105,1000)*9)
assert b<P(U)
print('All spherical cap constants checked.',float(b),'<',float(P(U)))

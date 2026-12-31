"""Arithmetic of the uniform bounds for a quadratic threshold.
Squaring makes every comparison rational. Ratios for all subsequent
indices are bounded analytically in the paper.
"""
from fractions import Fraction as Q
from math import factorial as fac

K=2**24
C=2**26
assert __debug__

def large_shifts(h,e,special=False):
    n=2*h+e
    if special:
        assert h==2 and e==1
        r=Q(5,4)*(n+1)*12**h*6
        factor=(33*n)**3
    else:
        r=Q(3)*(n+1)*18**h*9**e
        factor=(4*(33*n)**5)**e
    return (r*24**n/fac(n))**2*n**n*factor

def constants(h,e):
    n=2*h+e
    short=16*(n+1)*96**n
    prefix=Q(3,2)**h/fac(n)
    first=4*prefix*(53*n)**n
    rest=6*prefix*18**n*(8*n)**(h+2*e)
    touched=e*4*prefix*(450*n*n)**(h+1)
    pair=e*15*n*n*prefix*(450*n*n)**h
    return short,first,rest,touched,pair

for h,e,special in [(1,0,False),(2,1,True),(3,1,False)]:
    b=large_shifts(h,e,special)
    assert b<K**(2*h)
    print('rough',h,e,'squared fraction of budget',float(b/K**(2*h)))
for h,e in [(1,0),(2,1)]:
    b,*c=constants(h,e)
    assert b<K**h and sum(c)<K**h
    print('interior',h,e,'short',float(Q(b,K**h)),'long',float(sum(c)/K**h))

# The numerical cutoffs for the uniform ratios in the text.
assert max(18*24**2*2*3*6,2*96**2,2*53**2*9,
           2*450*2*9*2,2*18**2*8*9)<K
assert 64*Q(1,C)<1
assert Q(5,4)*40/(1-Q(40,C))<64
assert Q(K,C-K)<=Q(1,3)
assert 3*(Q(1,C)+Q(1,C**2))+Q(K,C)**2/(1-Q(K,C))<Q(1,10)
assert Q(16,C)+Q(1,10)<Q(1,8)
print('PASS constants, geometric tails and gap corrections')

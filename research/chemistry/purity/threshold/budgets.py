"""Rational arithmetic for the estimates after the six low levels.
Run with python3 -I budgets.py. Each number already includes 256^(-h).
No floating-point quantity is used in an assertion.
"""
from fractions import Fraction as Q
from math import factorial as fac, prod
from functools import lru_cache

C = 256
cutoff = 18

def positive_exp_bound(x, order=18):
    assert 0 <= x < order
    return (sum(x**i/fac(i) for i in range(order))
            + x**order/fac(order)/(1-x/(order+1)))

def elementary():
    # The gap correction and product bounds.
    assert Q(5,4)*40/(C-40) < 1
    assert positive_exp_bound(Q(1,C)) < Q(4,3)
    # The absolute series of a position.
    L = Q(21,10)
    eps = Q(1,6)
    slope = 2 + L**2+L+1 + L*L
    intercept = 1+L + L/2 + (1+L)*eps*(1+Q(1,64))
    assert slope/2+intercept <= 12
    assert (L+eps)*L+4 < 9
    ratio = Q(261,100)
    assert Q(1,2)+L+eps/64 <= ratio
    assert L*ratio**2+(L**2+L+1+2+eps*L)*ratio+9 < 50
    assert 50+4+6 <= 64
    # The first exponential is for comparison with the signed leading
    # term at u=1/(20N). The second is per position at u=1/32, N>=11.
    exponent = (12+2*eps)/20 + Q(64,400)*eps/(1-3*eps/20)
    assert positive_exp_bound(exponent) < 2
    u = Q(1,32)
    assert positive_exp_bound((12+Q(2,11))*u+64*u*u/(1-3*u)) < Q(8,5)
    # Absolute sum over the four letters on the half-radius circle.
    assert Q(3,2)*((1+eps+(2+eps/2+1)*Q(4,3))/(1-eps/256)+1) < 10
    assert 1+(1+Q(1,2)*(Q(1,2)+eps))/(4*(1-Q(1,2)*(Q(1,2)+eps))) <= Q(3,2)
    print('PASS elementary estimates')

def small(h, e):
    n = 2*h+e
    factor = 17*n**3 if e else Q(3*n,5)
    return Q(5,2)*factor*4**n*Q(5*n,2)**h/(fac(n)*C**h)

@lru_cache(None)
def mixed(n, m, u, j):
    def comparison(i):
        radius = Q(i,32)
        b = radius*m/n
        g = radius-b
        return ((Q(5,4)+radius)**(3*u)
                / (Q(3,4)*(1-4*b/3)**2*(Q(3,4)-b))**j
                / b**m/g**(n-m))
    return min(comparison(i) for i in range(1,17))

def short(h, e):
    n = 2*h+e
    if h >= cutoff:
        return Q(12*(n+1)*52**n, (2*n)**(h-2*e)*C**h)
    bounds = []
    for d in range(1+e, n+1, 2):
        s = d//2
        w = d-s
        total = 0
        for m in list(range(d))+[d-1]+list(range(d+1, n+1)):
            j = max(0, d-m)
            u = (j+n-m-1)//2 if j else h-w
            assert u >= 0 and j <= n-m and (u <= n-m if j else 2*u <= n)
            total += mixed(n, m, u, j)
        if e:
            scale = Q(2,(2*n)**(h-2)) if s == 1 else Q(2,(s-1)*(2*n)**(h-1))
        else:
            scale = Q(1,(2*n)**h)
        bounds.append(2*Q(5,4)**w*scale*total/C**h)
    return max(bounds)

def middle(h, e):
    n = 2*h+e
    return Q(5,4)**h/(fac(n)*C**h)

def low(h, e):
    n = 2*h+e
    return middle(h,e)*Q(5,4)*Q(6,5)**e*(20*n*n)**h

def exceptional(h, e):
    if not e:
        return Q(0)
    n = 2*h+1
    return middle(h,1)*Q(5,4)*Q(8,5)**n*(32*n)**h*(12*n+20)

def high(h, e):
    n = 2*h+e
    if h >= 11:
        return middle(h,e)*Q(3,2)*10**n*(2*n)**(h+2*e)
    z = Q(3,4*n)
    total = Q(0)
    for a in range(n+1):
        for b in range(n+1-a):
            for g in range(n+1-a-b):
                v = n-a-b-g
                alpha = prod(1+i*z for i in range(a))/(1-a*z)
                beta = prod((1+(j+1)*z)*(2+Q(1-e,2*n)+j*z) for j in range(b))
                gamma = prod((1+abs(l-a)*z)**2 for l in range(g))
                last = prod(1+abs(b-i)*z for i in range(v))
                den = (prod(1-z*abs(h-i) for i in range(b+g))*(1-z/128)**(a+b))
                tilt = 1+(1+abs(h-a-b)*z)/(4*(1-abs(h+1-b-g)*z))
                total += (alpha*beta*gamma*last*tilt
                          / (fac(a)*fac(b)*fac(g)*fac(v)*den))
    factor = (1+Q(1,2*n))/h if e else Q(1)
    return total*z**(-h-2*e)*Q(5,4)**h*factor/C**h

def ratios():
    # At h>=18 and n>=36 these are upper bounds for the five
    # successive ratios, in the order used below.
    n = 36
    small_ratio = 2*3*16*Q(5,2)*Q(n+2,(n+1)*(n+2)*C)
    short_ratio = Q(2*52**2,2*n*C)
    low_ratio = Q(5,4)*20*Q(n+2,n+1)*Q(15,2)/C
    exceptional_ratio = 2*Q(5,4)*Q(8,5)**2*32*3/((n+1)*C)
    high_ratio = Q(5,4)*100*2*Q(4,(n+1)*C)
    for r in [small_ratio, short_ratio, low_ratio, exceptional_ratio, high_ratio]:
        assert r < Q(4,5)
    print('PASS successive ratios from level', cutoff)

def main():
    if not __debug__:
        raise SystemExit("Keep Python assertions enabled")
    elementary()
    ratios()
    for e in (0,1):
        low_levels = [3,6,20,136] if e else [1,16]
        charge = Q(16,C)*e
        charge += sum(Q(m,C**i) for i,m in enumerate(low_levels,1))
        for h in range(len(low_levels)+1, cutoff+1):
            parts = [bound(h,e) for bound in (small, short, low, exceptional, high)]
            # All five estimates are positive. Add them for a simple
            # common majorant irrespective of which domain applies.
            term = sum(parts)*(5 if h == cutoff else 1)
            charge += term
            print('even' if e else 'odd', h, *('%.5g' % t for t in parts))
            assert type(charge) is Q
        print('Sum below', Q(charge.numerator*10000//charge.denominator+1,10000))
        assert charge < (Q(1,4) if e else Q(1,2))
    print('PASS tail comparisons')

if __name__ == '__main__':
    main()

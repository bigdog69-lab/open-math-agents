"""The low even levels for a quadratic threshold. Standard library only.
Usage: python3 -I polynomial.py
Every variable represents a nonnegative integer. Keep assertions enabled.
"""
from collections import defaultdict
from math import factorial
from fractions import Fraction

# A sparse integer polynomial in X,T,S,P. Encode exponents as base-128
# digits, with X least significant. Check the total degree before each
# multiplication, so there is no possibility of a carry.
class Poly:
    def __init__(self, data, degree=0):
        if isinstance(data, int):
            data = {0: data}
        self.p = {k: c for k, c in data.items() if c}
        self.degree = degree
    def __add__(self, q):
        if isinstance(q, int):
            q = Poly(q)
        r = defaultdict(int, self.p)
        for k, v in q.p.items():
            r[k] += v
        return Poly(r, max(self.degree, q.degree))
    def __neg__(self):
        return Poly({k: -v for k, v in self.p.items()}, self.degree)
    def __sub__(self, q):
        return self + (-q)
    def __mul__(self, q):
        if isinstance(q, int):
            q = Poly(q)
        assert self.degree + q.degree < 128
        r = defaultdict(int)
        for x, v in self.p.items():
            for y, w in q.p.items():
                r[x+y] += v*w
        return Poly(r, self.degree + q.degree)
    __radd__ = __add__
    __rmul__ = __mul__

X, T, S, P = [Poly({128**j: 1}, 1) for j in range(4)]

def product(factors, coefficient=1):
    value = Poly(coefficient)
    for f in sorted(factors, key=lambda v: len(v.p)):
        value = f*value
    return value

def falling(z, m):
    assert m >= 0
    return [z-i for i in range(m)]

def rising(z, m):
    assert m >= 0
    return [z+i for i in range(m)]

def tuples(n, m):
    for b in range(m+1):
        for g in range(n-m+1):
            yield m-b, b, g, n-m-g

def region(h, s0, t0, xpos):
    # Large s is used only at h=1, where s>=2.
    large = s0 > h
    assert not large or (h, s0, t0, xpos) == (1, 2, 0, False)
    n = 2*h+1
    s = S+s0 if large else Poly(s0)
    tfree = s0+t0 == h+1
    t = T+t0 if tfree else Poly(t0)
    x = X if large else (1+X if xpos else Poly(0))
    d = 2*s
    d0 = 2*s0
    y = x+d
    k = t+y
    A = t+s
    a = k*k+P
    j0 = min(h+1, t0+s0)
    ell = min(n, d0-1)
    width = n if large else d0
    factorial_scale = factorial(n)*(2*h-1)*(2*h+1)
    # Denominator lists of Section 10. Each has strictly positive factors.
    fy = falling(y-1, ell)
    fa = falling(A, j0)
    fd = [] if large else falling(t+d, d0)
    prod1 = falling(a+y+d, n)
    prod2 = rising(a+x+1, width)
    rr = {j: A+1-j for j in range(-h, j0+1)}

    def tilt(j, u):
        return [4*rr[j]+u] + [r for i, r in rr.items() if i != j]

    def normalized(alpha, beta):
        return [a]*(alpha+beta) + prod1[alpha:] + prod2[beta:]

    def coeff(alpha, beta, gamma, v, divisor=1):
        for index in (alpha, beta, gamma, v):
            divisor *= factorial(index)
        q, r = divmod(factorial_scale, divisor)
        assert not r
        return q

    value = Poly(0)
    for m in range(ell+1):
        u = s+h-m
        for al, b, g, v in tuples(n, m):
            j = b+g-h
            if j > j0:
                assert not tfree and g > t0+al
                continue
            den = [y-i for i in range(ell+1) if i != al]
            factors = (den + fd + tilt(j, u) + normalized(al, b)
                       + falling(y, al) + falling(x+b, b)
                       + rising(y-al, g) + falling(x+b, v)
                       + falling(t+d, b) + falling(t+al, g)
                       + falling(A-j, j0-j))
            value += product(factors, (-1)**(al+v)*coeff(al, b, g, v))

    def in_range(index, u):
        if not xpos and index == 0:
            return False
        if not tfree and index > d0+t0:
            return False
        # A zero above k in a free-t region is supplied by a factor
        # k-r+1,...,k-r+u. Below length 2u+1 use (r-1)_fall(2u).
        if tfree:
            assert index <= d0+t0+u
        return True

    if not large:
        # First two lines and their correction. Terms at q<0 have
        # r<2u+1 and hence zero f_u.
        u = h-s0
        for j in range(1, 2*u+2):
            for al, b, g, v in tuples(n, d0+j):
                if not in_range(b+g, u):
                    continue
                r = x+b+g
                factors = ([y] + falling(y, d0) + falling(t+d, s0)
                           + fy + fa + fd + [a]*d0 + falling(a+y, al)
                           + prod1[al:] + falling(r-1, 2*u)
                           + rising(k-r+1, u) + tilt(b+g-h, Poly(u)))
                weight = -coeff(al, b, g, v)
                if u and j == 1:
                    weight += coeff(al, b, g, v, 2*u+1)
                value += product(factors, (-1)**(b+v)*weight)

        # Adjacent correction to III. The two products indexed by b
        # cancel (p+1)^2 and (k-p) respectively.
        u += 1
        for al, b, g, v in tuples(n, d0-1):
            if not in_range(b+1+g, u):
                continue
            r = x+b+1+g
            factors = (2*[x+1+i for i in range(d0) if i != b]
                       + [t+d-i for i in range(d0) if i != b]
                       + fa + falling(t+d, s0) + normalized(al, b)
                       + falling(r-1, 2*u) + rising(k-r+1, u)
                       + tilt(b+g-h, Poly(u)))
            value += product(factors, (-1)**(b+v)*coeff(al, b, g, v, 2*u+1))

    # k^(2h) times b+g, cleared against the identical denominator.
    common = prod1 + prod2 + fd + [k]*(2*h)
    extra = list(rr.values())
    c = 4*factorial_scale
    rhs = product(common + fy[1:] + fa + extra, c)
    rhs += product(common + fy + fa[1:] + extra + [s, d-1], c)
    rhs += product(common + fy + fa[1:] + [y, (s-1)*A+s*s]
                   + [r for j, r in rr.items() if j not in (0, 1)], c)
    assert rhs.p and min(rhs.p.values()) > 0
    largest = Fraction()
    for key, z in value.p.items():
        if z > 0:
            largest = max(largest, Fraction(z, rhs.p[key]))
    assert largest <= 3
    print('PASS', h, s0, t0, int(xpos), len(rhs.p), len(value.p), largest, flush=True)
    return largest

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Python assertions are required')
    for h in (1, 2):
        ratios = [region(h, s, t, choice)
                  for s in range(1, h+1) for t in range(h+2-s)
                  for choice in (False, True)]
        if h == 1:
            ratios.append(region(1, 2, 0, False))
        print('level', h, 'regions', len(ratios), 'largest ratio', max(ratios))

"""Exact low levels of the fermionic interval calculation.
Python 3.10+ and python-flint. No floating point or random tests in this proof.
The indeterminates in each orthant are X, T, S, P, in that order.
"""
from collections import Counter
from math import factorial as fac, prod
from flint import fmpz_mpoly_ctx

ctx = fmpz_mpoly_ctx.get(('X', 'T', 'S', 'P'))
X, T, S, P = ctx.gens()
one = ctx.constant(1)

def falling(z, degree):
    assert degree >= 0
    return prod((z-i for i in range(degree)), start=one)

def rising(z, degree):
    assert degree >= 0
    return prod((z+i for i in range(degree)), start=one)

def region(h, e, s0, t0, positive):
    """Return numerator of S_h, right-hand scale, and common denominator."""
    assert e in (0, 1) and 1 <= h <= (4 if e else 2)
    n = 2*h+e
    long = s0 == h+e
    assert 0 <= s0 <= h+e and s0+1-e >= 1 and 0 <= t0 <= h+e-s0
    assert not long or (not t0 and not positive)
    free = t0+s0 == h+e
    x = X if long else (X+1 if positive else 0*one)
    t = T+t0 if free else t0*one
    s = S+s0 if long else s0*one
    w0 = s0+1-e
    d0 = s0+w0
    d = 2*s+1-e
    y = x+d
    k = y+t
    A = t+s
    # In long gaps we defer substituting a = 8*k^2 + P for speed.
    a = P if long else 8*k*k+P
    ell = min(n, d0-1)
    J = min(h+e, s0+t0)
    width = min(n, d0)
    mult = fac(n)*prod(2*l+1 for l in range(1, h+1))
    fd = one if long else falling(t+d, d0)
    fy = falling(y-1, ell)
    fa = falling(A, J)
    shifts = range(-h, J+1)
    R = 4*prod(A+1-i for i in shifts)
    prod_a = falling(a+y+d, n)*rising(a+x+1, width)
    den = mult*R*fa*fy*fd*prod_a

    def shift(poly):
        if not long:
            return poly
        by_power = [{} for _ in range(n+width+1)]
        for (i, j, l, p), coeff in poly.to_dict().items():
            by_power[int(p)][i,j,l,0] = coeff
        z = 0*one
        for block in reversed(by_power):
            z = z*(8*k*k+P)+ctx.from_dict(block)
        return z

    def tilt(idx, u):
        if idx > J:
            assert not free
            return 0*one
        assert idx >= -h
        return (4*(A+1-idx)+u)*prod(A+1-i for i in shifts if i != idx)

    def weight(al, b, g, v, extra=1):
        assert al+b+g+v == n
        q, r = divmod(mult, fac(al)*fac(b)*fac(g)*fac(v)*extra)
        assert r == 0
        return q

    def normalized(poly, al, b):
        # Product ratio of the first two families times prod_a.
        for i in range(al, n):
            poly = poly*(a+y+d-i)
        for i in range(b, width):
            poly = poly*(a+x+1+i)
        return poly*a**(al+b)

    # Family I, in the factorial form of the long-gap calculation.
    z = 0*one
    for al in range(ell+1):
        q = y-al
        den_y = prod((y-i for i in range(ell+1) if i != al), start=one)
        for b in range(ell+1-al):
            u = s+h-al-b
            p = x+b
            outer = den_y*falling(y, al)*rising(x+1, b)*falling(t+d, b)
            block = 0*one
            for g in range(n-al-b+1):
                v = n-al-b-g
                idx = b+g-h
                if idx > J:
                    assert not free and g > t0+al
                    continue
                term = (rising(q, g)*falling(p, v)*falling(t+al, g)
                        * falling(A-idx, J-idx)*tilt(idx, u))
                block += term*((-1)**(1-e+al+v)*weight(al, b, g, v))
            z += normalized(outer*block, al, b)*fd

    if not long:
        def numerator(beta_plus_gamma, u):
            if not positive and beta_plus_gamma == 0:
                return 0*one
            if not free and beta_plus_gamma > d0+t0:
                return 0*one
            if free:
                assert beta_plus_gamma <= d0+t0+u
            r = x+beta_plus_gamma
            return falling(r-1, 2*u)*rising(k-r+1, u)

        # Family II. The two omitted b factors account for (p+1)^2 and k-p.
        u = h-w0+1
        for b in range(d0):
            al = d0-1-b
            q1 = prod(((x+1+i)**2 for i in range(d0) if i != b), start=one)
            q2 = prod((t+d-i for i in range(d0) if i != b), start=one)
            block = 0*one
            for g in range(2*u+1):
                v = 2*u-g
                term = numerator(b+1+g, u)*tilt(b+g-h, u)
                block += term*((-1)**(b+v)*weight(al, b, g, v, 2*u+1))
            z += normalized(block, al, b)*q1*q2*falling(t+d, w0)*fa

        # Family III with its adjacent correction.
        u -= 1
        outer = y*rising(x+1, d0)*falling(t+d, w0)*fa*fy*fd
        block = 0*one
        for j in range(1, 2*u+2):
            for b in range(d0+j+1):
                al = d0+j-b
                ratio = a**d0*falling(a+y, al)*falling(a+y+d-al, n-al)
                for g in range(2*u+2-j):
                    v = 2*u+1-j-g
                    term = numerator(b+g, u)*tilt(b+g-h, u)
                    c = -weight(al, b, g, v)
                    if j == 1 and u:
                        c += weight(al, b, g, v, 2*u+1)
                    block += ratio*term*((-1)**(b+v)*c)
        z += outer*block

    if e:
        # The factor b_* = b+g from the paper.
        base = (A*falling(y-2, ell-1)+s*(d-1)*fy)*falling(A-1, J-1)*R
        bonus = (4*y*((s-1)*A+s*s)*fy*falling(A-1, J-1)
                 *prod(A+1-i for i in shifts if i not in (0, 1)))
        rhs = mult*fd*prod_a*k**(2*h)*(base+bonus)
    else:
        rhs = den*k**(2*h)
    return shift(z), shift(rhs), shift(den)

# The first amount pays for common monomials. The second pays for
# terms interpolated between a negative term and a scale monomial.
limits = {0: [(1,0), (8,8)], 1: [(3,0), (2,4), (4,16), (8,128)]}

def audit(z, rhs, h, e):
    # Power indices from FLINT can be arbitrary precision integers.
    Z = {tuple(map(int,k)):int(c) for k,c in z.to_dict().items()}
    W = {tuple(map(int,k)):int(c) for k,c in rhs.to_dict().items()}
    assert W and min(W.values()) > 0
    degree = max(sum(m)+m[-1] for m in W)
    pairs = {}
    share = Counter()
    direct, extra = limits[e][h-1]
    dirs = sorted((u, 1-r-u, r, 0) for r in range(1, 8) for u in range(1-r, 1))
    for m, c in Z.items():
        if c <= 0:
            continue
        if m in W:
            assert c <= direct*W[m], (m, c, W[m])
            continue
        j = sum(m)+m[-1]-degree
        assert 0 < j < h
        score = 0
        for delta in dirs:
            high = tuple(p+(h-j)*v for p,v in zip(m, delta))
            a = -Z.get(high, 0)
            if a <= 0:
                continue
            low = tuple(p-j*v for p,v in zip(m, delta))
            b = W.get(low, 0)
            if b > 0 and a**j*b**(h-j) > score:
                score = a**j*b**(h-j)
                best = high, low
        assert score > 0, m
        high, low = best
        pairs[m] = high, low, j
        assert high not in W and Z[high] < 0
        share[high] += 1
        share[low] += 1
    for m, (high, low, j) in pairs.items():
        assert tuple(h*v for v in m) == tuple(j*a+(h-j)*b for a,b in zip(high, low))
        lhs = Z[m]**h*(share[high]*j)**j*(share[low]*(h-j))**(h-j)
        budget = h**h*(-Z[high])**j*(extra*W[low])**(h-j)
        assert lhs <= budget, m
    return len(Z), len(W), len(pairs)

def regions():
    for e in (0, 1):
        for h in range(1, len(limits[e])+1):
            for s in range(e, h+e):
                for t in range(h+e-s+1):
                    for positive in (False, True):
                        yield h, e, s, t, positive
            yield h, e, h+e, 0, False

def main():
    if not __debug__:
        raise SystemExit("Keep Python assertions enabled")
    count = extra = 0
    for h, e, s, t, positive in regions():
        z, rhs, den = region(h, e, s, t, positive)
        nz, nw, bill = audit(z, rhs, h, e)
        count += 1
        extra += bill
        print('PASS', h, e, s, t, int(positive), nz, nw, bill, flush=True)
        del z, rhs, den
    print('Checked', count, 'regions and', extra, 'interpolated monomials.')
    for e in limits:
        print('even' if e else 'odd', 'upper constants', *(a+b for a,b in limits[e]))

if __name__ == '__main__':
    main()

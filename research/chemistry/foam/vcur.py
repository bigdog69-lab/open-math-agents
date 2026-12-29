"""Exact certificate for a curved body-centred cubic fundamental domain.

Run with Python 3.10 or later. No dependencies outside the standard library.
All proof comparisons are rational. See the accompanying paper for the geometry.
"""
from fractions import Fraction as R
from math import comb, factorial as fact, lcm
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def ids(d):
    return [(i, j) for i in range(d+1) for j in range(d+1-i)]


def gradient(f, d):
    """From Bernstein coefficients of degree d to two arrays of degree d-1."""
    return tuple({(i, j): d * (f.get((i+p, j+q), 0) - f.get((i, j), 0))
                  for i, j in ids(d-1)} for p, q in [(1, 0), (0, 1)])


def check(f, d, den, lo, hi):
    """Bound the polynomial by the convex hull of its degree-30 coefficients."""
    for k in range(d+1, 31):
        f = {(i, j): i * f.get((i-1, j), 0) + j * f.get((i, j-1), 0)
             + (k-i-j) * f.get((i, j), 0) for i, j in ids(k)}
        den *= k
    assert lo*den <= min(f.values()) <= max(f.values()) <= hi*den


def weights(n):
    """Closed Newton-Cotes weights for integral from 0 to 1, nodes i/n."""
    # G(x) = prod(x-j) for j=0,...,n in increasing coefficient order.
    g = [1]
    for j in range(n+1):
        g = [a-j*b for a, b in zip([0]+g, g+[0])]
    m = lcm(*range(1, n+2))
    integrals = [n**k * (m//(k+1)) for k in range(n+1)]
    w = []
    for i in range(n+1):
        # Synthetic division by x-i, followed by integration at x=nt.
        a = total = 0
        for k in reversed(range(n+1)):
            a = g[k+1] + a*i
            total += a * integrals[k]
        assert g[0] + a*i == 0
        w.append(total * comb(n, i) * (-1)**(n-i))
    scale = m*fact(n)
    for k in range(n+1):
        assert sum(b * i**k for i, b in enumerate(w))*(k+1) == scale*n**k
    return w, scale


def at_x(f, d, x, n):
    """Coefficients in y at u=x/n and v=(1-u)y/n, scaled by n^(2d)."""
    c = [0]*(d+1)
    for (i, j), b in f.items():
        k = d-i-j
        a = b * comb(d, i) * comb(d-i, j) * (x*n)**i * (n-x)**(d-i)
        # u=x*n/n², v=(n-x)*y/n², 1-u-v=(n-x)*(n-y)/n².
        for l in range(k+1):
            c[j+l] += a * comb(k, l) * n**(k-l) * (-1)**l
    return c[::-1]


def horner(c, i):
    a = 0
    for k in c:
        a = a*i + k
    return a


def root_integral(p, q, d, den, dual):
    """Upper bound in the primal case and lower bound in the dual case."""
    r = R(59, 50) if dual else R(17, 10)
    # The dual coefficient bounds give |(T-r²)/r²| <= 1/8 on the triangle.
    if dual:
        assert (1-R(1, 8))*r*r <= 2-2*R(59, 100)**2-R(21, 100)**2
        assert 2-2*R(49, 100)**2 <= (1+R(1, 8))*r*r
    order = 10 if dual else 9
    n = 2*d*order+1
    ws, scale = weights(n)
    b = den*n**(2*d)
    bot = b*b * r.numerator**2
    sums = [0]*(1+order)
    for x in range(n):
        P, Q = at_x(p, d, x, n), at_x(q, d, x, n)
        row = [0]*(1+order)
        for y, weight in enumerate(ws):
            a, c = horner(P, y), horner(Q, y)
            if dual:
                v = 2*b*b-2*a*a-c*c
            else:
                v = 2*b*b+(b-4*c)**2+32*(a-c)**2
            z = v*r.denominator**2-bot
            row[0] += weight
            for k in range(1, order+1):
                weight *= z
                row[k] += weight
        for k in range(order+1):
            sums[k] += row[k]*ws[x]*(n-x)
    # The affine-in-each-variable substitution has Jacobian 1-x/n.
    base = scale**2 * n
    assert base == 2*sums[0]
    s, c = R(0), R(1)
    for k, moment in enumerate(sums):
        if k:
            c *= R(3-2*k, 2*k)
        if dual and k == order:
            assert c < 0
            c *= R(8, 7)
        s += c*R(moment, base*bot**k)
    return s*r


def verify(data):
    d, den = data["degree"], data["denominator"]
    assert d == 16 and den == 10**10
    F, H = data["primal"], data["dual"]
    assert all(type(k) is int for k in F+H)
    f = dict(zip([(i, j) for i, j in ids(d) if j > 0], F, strict=True))
    h = dict(zip([(i, j) for i, j in ids(d) if i > 0 and i+j < d], H, strict=True))
    # f vanishes on v=0. The stream function is u/2 + h.
    U, V = gradient(f, d)
    check(f, d, den, -R(1, 50), R(1, 50))
    for q in U, V:
        check(q, d-1, den, -R(1, 20), R(1, 20))
    edge = R(sum(f.get((i, d-i), 0) for i in range(d+1)), den*(d+1))
    A = 3 + 24*edge + 12*root_integral(U, V, d-1, den, False)
    upper = R(53062760204, 10**10)
    assert 0 < A**3 < 16*upper**3
    print("PASS   BCC trial perimeter < 5.3062760204", flush=True)
    B, Q = gradient(h, d)
    P = {t: den//2 + B[t]-Q[t] for t in B}
    check(P, d-1, den, R(49, 100), R(59, 100))
    check(Q, d-1, den, -R(21, 100), R(21, 100))
    linear = R(sum(P.values()), den*d*(d+1))
    L = 3 + 12*(linear + root_integral(P, Q, d-1, den, True))
    lower = R(53062760195, 10**10)
    assert 16*lower**3 < L**3 < A**3
    print("PASS   sector infimum > 5.3062760195", flush=True)
    return A, L


if __name__ == "__main__":
    verify(json.loads(Path(__file__).with_name("coeff16.json").read_text()))

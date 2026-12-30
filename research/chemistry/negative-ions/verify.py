"""Independent rational arithmetic checks for Bounds.md. Requires SymPy."""
from math import comb
from sympy import Poly, Rational as Q, cancel, expand, symbols

if not __debug__:
    raise RuntimeError("Run without -O so that the checks are executed.")

r, t, u, x, d = symbols("r t u x d")


def eq(lhs, rhs=0):
    assert cancel(lhs - rhs) == 0, cancel(lhs - rhs)


def coeff(f, v, a, b, degree=None):
    """Normalized Bernstein coefficients on [a,b], or Taylor at a for b=None."""
    p = Poly(expand(f.subs(v, a + (1 if b is None else b-a)*x)), x)
    n = int(p.degree()) if degree is None else degree
    assert p.degree() <= n
    if b is None:
        return [p.nth(i) for i in range(n+1)]
    return [expand(sum(p.nth(i)*Q(comb(j, i), comb(n, i)) for i in range(j+1)))
            for j in range(n+1)]


def partition(f, v, cuts):
    for a, b in zip(cuts, cuts[1:]):
        assert min(coeff(f, v, a, b)) >= 0, (f, a, b)


def bisect(f, a=Q(0), b=Q(1)):
    if min(coeff(f, t, a, b)) >= 0:
        return 1
    assert b-a >= Q(1, 1024)
    m = (a+b)/2
    return bisect(f, a, m) + bisect(f, m, b)


def residual(lam, h, bound):
    p = (1-u*t**2)/4
    z = (1-2*p-t**2)/2
    kernels = [z, 4*p*z, z**2-p**2/3, z**3-3*z*p**2/5]
    assert len(lam) == 4 and min(lam) >= 0
    eq(sum(Q(a, m) for a, m in zip(lam, [4, 4, 24, 160])), h)
    return expand(1-2*p-t*(bound + sum(a*b for a, b in zip(lam, kernels))))


def uniform():
    A = Q(37, 20) - Q(27, 16)/(Q(9, 4) + t**2)
    cost = 3*A + t*A.diff(t) - (t*A+Q(3, 4))**2/(t**2+Q(3, 4))
    sextic = (1968*t**6-17760*t**5+52320*t**4-63720*t**3
              + 65016*t**2-53460*t+17739)
    scale = cancel((cost-Q(91, 50))*(t**2+Q(3, 4))*(t**2+Q(9, 4))**2/sextic)
    assert scale.is_Rational and scale > 0, scale
    eq(sextic, 17739*(1-110*t/73+3280*t**2/17739+821*t**3/17739)**2
       + Q(1326988, 73)*(t-2024913*t**2/1326988+431731*t**3/1326988)**2
       + Q(10315907165, 322458084)*(t**2-2311550927*t**3/10315907165)**2
       + Q(43907192719, 10315907165)*t**6)
    eq(Q(3, 2)-Q(91, 100), Q(59, 100))
    assert Q(59, 50)**2 < 4*Q(7, 30)*Q(3, 2)
    print("Radial square, sextic and cost verified.")
    a, h = Q(5, 7), Q(1513, 1920)
    b = Q(7, 30)*a*a
    bound = a+b*t+(1-t)**6/20
    f = residual([Q(13, 24), Q(37, 24), Q(77, 16), Q(32, 3)], h, bound)
    l = coeff(f, u, 0, Q(3, 10), 3)
    w = coeff(f, u, Q(3, 10), 1, 3)
    eq(l[-1], w[0])
    count = [bisect(p) for p in l+w[1:]]
    print("General pair inequality verified. Numbers of t intervals", count)
    bisect(a-h+7*b*t/4+(1-t)**6/5)
    bisect(bound - (1+h)/3 - Q(7, 270)*t)
    # n = 4+r, r >= 0
    n = 4+r
    eq(n**2-7*n/4-(n-1)**2, r/4)
    print("Diagonal inequality and the small n exception verified.")

def small_charges():
    h = Q(59, 120)
    eq(Q(3, 5)+h/5, Q(419, 600))
    eq(Q(7, 30)*Q(3, 5)**2, Q(21, 250))
    f = residual([Q(3, 10), Q(5, 4), Q(5, 2), 0], h, Q(419, 600)+21*t/250)
    P = 500-1190*t-84*t**2+1400*t**3-625*t**5
    eq(f, P/1000+u*t**2*(Q(1, 2)-59*t/120)+5*u**2*t**5/24)
    partition(P, t, [0, Q(5, 8), Q(3, 4), 1])
    assert Q(1, 2)>h
    h, m = Q(2, 9), Q(6, 7)
    k = (1+h)/2
    q = k+h+2*h*m**2
    L, U = symbols("L U")
    X = (U-d**2)/2
    a = 4*h*m-q**2/2
    eq(L*(U+Q(3, 2)) - d*(k*L**2 + 4*h*X + Q(18, 25)*L),
       (L-2*h*d)*(U-L**2/2) + L*(L-q*d)**2/2 + 2*h*d*(d-m*L)**2
       + L*(Q(3, 2)-18*d/25 + a*d**2))
    assert Q(18, 25)**2 < 6*a and 2*h <= 1
    assert Q(3, 4) - Q(1, 2)/(6*(Q(1, 2)+Q(9, 4))) <= Q(18, 25)
    assert k+h+Q(3, 4) <= 2
    assert 3*Q(3, 4) > 3*Q(59, 100)
    print("Lithium, beryllium and hydrogen refinements verified.")


def be_pair():
    h, k = Q(61, 96), Q(445, 576)
    eq((4+h)/6, k)
    b, a = Q(17, 100), Q(11, 450)
    f = residual([1, Q(5, 7), 4, Q(45, 7)], h, k+a*t)
    for i, w in enumerate(coeff(f, u, 0, 1, 3)):
        partition(w, t, [0, Q(1, 2), 1] if i else [0, Q(5, 8), Q(3, 4), Q(7, 8), 1])
    c = Q(421, 3000)
    assert 2*b < 1 and c < b and (c-Q(1, 84))**2 < 4*a*b
    eq(21*c, Q(2947, 1000))
    assert (4-Q(337, 1000))**2 >= Q(67, 5)
    eq(21*c+b*Q(67, 5), Q(209, 40))
    eq(Q(209, 40)-7*Q(11, 25)-2*Q(107, 100), Q(1, 200))
    print("Beryllium pair bound and final weighted margin 1/200 verified.")

def orbital():
    b, g, node = Q(17, 100), Q(107, 100), Q(3, 5)
    D = 3+12*r+32*r**2+64*r**3
    C = r**2+b
    A = r**2*C/2
    q = D.diff(r)/D
    B0 = cancel(A.diff(r)*q + A*(q.diff(r)-q**2))
    V = cancel((B0-Q(17, 25)*r)/r**2)
    eq(25*D**2*V, 984*r-5072*r**2+2368*r**3-256*r**4+32768*r**5)
    partition(cancel(D**2*(V+Q(1, 100))), r, [0, Q(1, 4), Q(1, 2), 1, None])
    eq(g-Q(1, 100), Q(3, 2)-Q(11, 25))
    print("Beryllium orbital potential verified.")
    T = 5+5*r+16*r**2
    Y = r*(15+40*r)/T-Q(1, 2)
    nu = Q(81, 100)
    # Machin's formula and alternating series give a rational upper bound.
    def atan_sum(m, count):
        return sum(Q((-1)**i, (2*i+1)*m**(2*i+1)) for i in range(count))
    pi_upper = 16*atan_sum(5, 5)-4*atan_sum(239, 2)
    assert 8/pi_upper**2 > nu
    angular = 2*r**2*Y + C*(Y+r*Y.diff(r)-Y**2+nu) - 2*(B0+g*r**2)
    P = cancel(50*D**2*T**2*angular)
    assert Poly(P, r).degree() == 12
    partition(P, r, [0, Q(1, 2), 1, None])
    print("Angular square verified.")
    H = 1+120*r+240*r**2+768*r**3
    F = Q(17, 3)+865136*r/3975+10752*r**2/5
    J = A/D**2
    k = 1/(r-node)+q-F/H
    eq((F/H - A.diff(r)/(2*A)).subs(r, node))
    radial = -cancel((J*k).diff(r)+J*k**2+g*r**2/D**2)
    P = cancel(2*D**4*H**2*radial/r)
    assert Poly(P, r).degree() == 13
    partition(P, r, [0, Q(1, 16), Q(1, 8), Q(1, 4), Q(1, 2), 1, None])
    partition(cancel(k*(r-node)*D*H), r, [10, None])
    v, slope, c = symbols("v slope c")
    W = D*v-c
    def derivative(f):
        return f.diff(r)+slope*f.diff(v)
    # Split off the J k square first to keep intermediate degrees small.
    eq(J*derivative(W)**2-derivative(A*q*v**2), A*slope**2-B0*v**2)
    # For arbitrary J, k and W, use their first jets at a point.
    j, jp, y, yp, w, wp, z = symbols("j jp y yp w wp z")
    m = -(jp*y+j*yp+j*y**2+z)
    boundary = (jp*y+j*yp)*w**2+2*j*y*w*wp
    eq(j*(wp-y*w)**2+m*w**2+boundary, j*wp**2-z*w**2)
    eq(g*r**2*W**2/D**2, g*r**2*(v-c/D)**2)
    print("Radial square, cancellation at the node and boundary sign verified.")


if __name__ == "__main__":
    uniform()
    small_charges()
    be_pair()
    orbital()

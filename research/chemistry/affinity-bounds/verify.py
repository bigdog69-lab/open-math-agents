"""Independent rational arithmetic checks for the electron affinity note. Requires SymPy."""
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


# Each angular certificate gives W = sum lambda_i K_i. We first check the
# diagonal normalization and then prove the pair inequality on a square.
standard = ((8, Q(47,2), Q(59,4), 22), Q(11513,13440),
            Q(4,5), Q(13,500), [0, Q(1,8), 1])
lithium = ((6, 8, 0, 0), Q(11,24), Q(59,100), Q(191,1000), [0, 1])
carbon = ((Q(198,25), Q(502,25), Q(39,4), 0), Q(1469,1920),
          Q(7407,10000), Q(37,400), [0, Q(1,4), 1])


def angular(data):
    lam, h, k, slope, grid = data
    p = (1-u*t**2)/4
    z = (1-2*p-t**2)/2
    K = [p*z, p*(z**2-p**2/3), z**3-3*z*p**2/5,
         z**4-6*z**2*p**2/7+3*p**4/35]
    assert min(lam) >= 0
    W = sum(a*b for a, b in zip(lam, K))
    eq(W.subs(t, 0), h)
    f = expand(1-2*p-t*(k+slope*t+W))
    boxes = 0
    for a, b in zip(grid, grid[1:]):
        for g in coeff(f, u, a, b):
            boxes += bisect(g)
    print("Angular inequality certified.", "h =", h, "Bernstein intervals =", boxes)


def ceiling(n, J=0):
    return Q(11,25)+Q(107,50)/(n+1)+J


def strip():
    n = symbols("n")
    h, k, slope = standard[1:4]
    cases = [(1, 0, 0, 0), (Q(4,5), Q(6,25), Q(3,100), Q(12,25))]
    for beta, D, J, delta in cases:
        assert h <= beta+D
        assert D**2 <= 4*J*delta
        P = (2*Q(68,25)*n*(slope*n+D+beta-h)*(n+1)**2 -
             (k*n-beta)**2*((Q(11,25)+J)*(n+1)+Q(107,50))**2)
        if delta:
            P -= (n-2)**2*(n-53)**2/15625
        assert min(coeff(P, n, 2, None)) >= 0
        print("Strip verified.", "offset =", beta, "delta =", delta)
    Z = symbols("Z")
    D = Z/5+h
    delta = Z*(Z+10)/13
    eq((Z+h-D)/Z, k)
    assert Q(3,8)**2 <= 2*Q(68,25)*slope
    R = 4*delta*(Q(3,8)-ceiling(Z)+delta*Q(68,25)/Z**2)-D**2
    assert min(coeff(cancel((Z+1)*R), Z, 2, None)) >= 0
    print("General ceiling verified.")


def cases():
    for Z, n, D, J, delta, kernel in [
        (2, 3, Q(24,25), Q(12,25), Q(12,25), standard),
        (3, 4, Q(11,10), Q(49,100), Q(12,25), lithium),
        (5, 7, Q(18,25), Q(27,100), Q(12,25), standard),
        (6, 8, Q(21,25), Q(267,1000), Q(499,1000), carbon)
    ]:
        N, b = n+1, Q(68,25*Z**2)
        h, A, B = kernel[1:4]
        k = (Z+h-D)/n
        assert k <= A
        assert (ceiling(n, J)/n)**2 <= 2*b*(A+B-k)
        if Z == 6:
            cut = Q(5)
            a = 1/(2*(cut+b*N))
            eq(a, Q(25,284))
            assert D**2 <= 4*(delta+a)*(J+delta*b)
            assert D**2 <= 4*delta*(J+delta*b+a*cut/N)
        else:
            assert D**2 <= 4*delta*(J+delta*b)
        assert delta < Q(1,2)
        print("Special case verified.", "Z =", Z, "n =", n, "delta =", delta)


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
    for case in (standard, lithium, carbon):
        angular(case)
    strip()
    cases()
    orbital()

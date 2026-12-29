"""Exact elementary estimates for Sliding triangular layers, pages 3 to 8.

Requires Python 3.9 or newer with assertions enabled. No external packages.
This checks scalar bounds only. The analytic argument is in paper.pdf.
"""

from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Enable assertions.")


def atan_unit(q):
    # Consecutive alternating sums for atan(1/q), q>1.
    assert q > 1
    n = 10
    top = sum(F((-1)**i, (2*i+1) * q**(2*i+1)) for i in range(n+1))
    return top - F(1, (2*n+3)*q**(2*n+3)), top


def exp_bounds(x):
    # Use degrees 0 through n, then majorize from n+1 by a geometric series.
    x = F(x)
    n = 40
    assert 0 < x < n+2
    term = y = F(1)
    for j in range(1, n+1):
        term *= x/j
        y += term
    return y, y + term*x/(n+1)/(1-x/(n+2))


def below(x):
    return exp_bounds(x)[0]


def above(x):
    return exp_bounds(x)[1]


def S(j, z):
    # Sum of n^2 z^(n-1) for n>=j.
    assert j > 0 and 0 < z < 1
    return z**(j-1)*(F(j*j)/(1-z)+2*j*z/(1-z)**2+z*(1+z)/(1-z)**3)


def pi_bounds():
    # Machin's identity.
    l, h = atan_unit(5)
    L, H = atan_unit(239)
    p, P = F("3.14159"), F("3.14160")
    assert p < 16*l-4*H <= 16*h-4*L < P
    return p, P


def check():
    p, P = pi_bounds()
    c = 4*p**2/3
    C = 4*P**2/3
    a, A = F("3.6275"), F("3.6277")
    assert a**2 < c < C < A**2
    b = F(2, 3)
    # Shell counts. If N<=3 then |m| and |n| are at most two.
    norms = [m*m-m*n+n*n for m in range(-2, 3) for n in range(-2, 3)]
    assert [norms.count(j) for j in (1, 2, 3)] == [6, 0, 6]
    z = F(9, 80)
    assert 1/below(c/6) < z
    assert p**2-C*(18*z**2+6*S(6, z)) > 6
    assert C*(6+18*z**2+6*S(4, z)) < 88
    print("OK  Fourier shells and both coefficients in (1)")

    # Direct space. F(t/6)>=t/6-log(3/2).
    assert below(F(5, 12)) > F(3, 2)
    assert 2-12*F(5, 12)/6 >= F(7, 6)
    assert 2*below(F(1, 2))-3 > F(1, 4)
    assert below(F(3, 2)) > 2
    assert below(6) > 400
    u = F(1, 400)
    assert 1+6*u/(1-u)**2 < 2
    assert 10*6*u/(1-u)**2 < F(1, 6)
    assert F(3, 4)-F(1, 6) > F(1, 2)
    print("OK  Vertex, edge, and Gaussian tail margins in (2)")

    # Integral fractions at the two endpoints.
    assert F("1.7")**2 < p and F("1.78")**2 > P
    assert F("1.735")**2 > 3 and F("2.445")**2 < 6
    assert max(C/t+b*b*t for t in (3, 4)) < F("5.73")
    assert max(C/t+b*b*t for t in (4, 6)) < F("5.07")
    assert above("5.73") < 310 and above("5.07") < 160
    assert below(2*b*a) > 125
    assert F("0.53")/310+F("0.89")/160 > F("1.78")*F(3, 2)/125/3
    assert 1/below(c/10) < F(3, 10)
    assert below(10) > 20000 and above(2*A) < 1500
    assert F(3, 8000)+F(1, 20000) < F("1.7")/3000
    print("OK  J(2/3) > I(2/3)/3 and J(1) > I(1)/2")

    eta = F(1, 125)
    assert S(2, eta) < F(1, 30)
    assert 1/(1-eta)**2-1 < F(1, 50)
    assert 88*max(3*F(3, 5), 2)*S(2, eta) < 6
    assert F(9, 4)/below(5*b*b*6) < F(1, 5)
    assert F(4)/(1-F(1, 5)) == 5
    assert 10*6*u < F(1, 2)
    print("OK  Shift and reversal bounds, including (3)")

    assert below(2*c/9) > 18
    q = F(1, 18)
    assert 6*q/(1-q)**2 < F(2, 5)
    assert above(2) < 8 and F(7, 5)**2 < 2
    assert F(6, 5*8) > F(14, 75)/F(7, 5)
    print("OK  Vertical convexity constants")


if __name__ == "__main__":
    check()

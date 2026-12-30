"""Exact arithmetic supporting Sections 6 to 11 of Gap.pdf.
Python 3, standard library only. This checks the listed identities and
constants. It does not certify the analytic steps or replace Lean.
"""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Please run this check with assertions active.")


def verify():
    c, b = F(66, 125), F(3, 10)
    # h(t) h(1-t) - 4 c^2 p^2 =
    # p (1-4p) (c^2 - cb - b^2 p) for p = t(1-t) in [0,1/4].
    assert c**2 - c*b - b**2/4 > 0
    assert (7*b)**2 <= 16*c**2
    # Polynomial identities of degree <= d are determined by values
    # on a grid with d+1 or more distinct entries in each variable.
    for j in range(7):
        t = F(j, 6)
        p = t*(1-t)
        h = c*t+b*p*(2*t-1)
        assert h*(c-h)-4*c**2*p**2 == p*(1-4*p)*(c**2-c*b-b**2*p)
    # Section 7. Each variable has degree at most four.
    for x, y, z in product(range(1, 6), repeat=3):
        cyc = [(x, y, z), (y, z, x), (z, x, y)]
        diff = ((x+y)*(y+z)*(z+x))**2 - sum(i*i*(j+k)**4 for i, j, k in cyc)
        cert = sum(i**4*j*k+i**3*j**3+i**3*j*j*k+i**3*j*k*k
                   for i, j, k in cyc) - 4*(x*y*z)**2
        assert diff == 2*cert

    def ceiling(Z, a, x):
        return sum((Z-x*j)**2 for j in range(a+1))/(2*(a+1))

    assert ceiling(2, 2, F(1)) == F(5, 6)
    assert ceiling(2, 2, 2*c) == F("0.81728")

    def binding(Z, N, z, t=F(2, 5)):
        S = F(N+6, 4)
        return S*z*z/(2*t)+sum((Z-z-j*c)**2 for j in range(N))/(2*(1-t))

    assert binding(2, 3, F(7, 10)) == F("3.332725")
    assert binding(2, 3, F(7, 10))-F(27, 16)**2 == F("0.48506875") < F(1, 2)
    assert binding(3, 5, 1) == F(284213, 30000) < F(19, 2)

    # Section 10. The pair tangent follows from (u-1)^2(u+2) >= 0,
    # with u = D/(vL). Its (r-s)^2 coefficient is nonnegative, since
    # v^2 >= 1/2 and (1/2)^3 > (1/4)^2.
    assert F(1, 2)**3 > F(1, 4)**2
    for N in range(2, 9):
        v2 = F(N, 2*(N-1))
        A2 = F((N-1)**3, 2*N)
        assert (6*(N-1)*v2-N)**2 == 64*v2**3*A2
        # 2N (A_N^2 - (N-3/2)^2 / 2) = 3N/4 - 1.
        assert 2*N*(A2-(N-F(3, 2))**2/2) == F(3, 4)*N-1 > 0

    # Section 11. The spin sum minus 8N/3 is (N-5)/3.
    assert F(675, 64) > F(13, 6)**3
    assert 2*F(13, 6)+3*3 == 5*F(8, 3)
    R = F(6, 7)
    assert 10*F(8, 3)**3/(27*F(19, 2)) > R**2
    assert F(32, 5) > (3-(R+1-F(3, 4)/R)/2)**2
    # N/(N+6) increases in N and the derivative lower bound is
    # weakest at Z=4. Use 7/5 as a strict lower bound on sqrt(2).
    assert 16*F(7, 13)*F(8, 3)**3/27 > F(12, 5)**2
    assert F(7, 5)**2 < 2
    assert F(11, 2)*F(7, 10)+F(1, 2)+F(6, 20)-F(20, 32) > 4
    assert F(7, 5)-F(6, 80)-F(5, 32) > 1


if __name__ == "__main__":
    verify()
    print("PASS: algebra and constants for the paper extension")

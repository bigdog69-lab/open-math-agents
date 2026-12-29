"""Exact arithmetic checks for the sharp three-oval example, using Python 3.9+."""
from fractions import Fraction as F
from verify import x, y, z

s = y+z
p = y*z
R = p-x*s-3*x*x
H4 = 4000*R*R + 4*(s+21*x)*(s-6*x)*(s-7*x)*(s-7*x) - p*x*x
coeff = {m[5:]: F(n, 4) for m, n in H4.items()}
assert len(coeff) == 15 and all(sum(i) == 4 for i in coeff)
boundary = {i: n for i, n in coeff.items() if min(i) == 0}
assert len(boundary) == 12 and min(boundary.values()) > 0
print("Coefficients of x^i y^j z^k")
for m in sorted(coeff, reverse=True):
    print(*m, coeff[m])


def Q(s):
    return (s+21)*(s-6)*(s-7)**2


def H(s, p):
    return 1000*(p-s-3)**2 + Q(s) - F(p, 4)


def D(s):
    return Q(s) - F(s+3, 4) - F(1, 64000)


def E(s):
    return H(s, F(s**2, 4))


for i, j in [(2, 5), (3, 3), (5, 2), (-1, -1)]:
    h = sum(v*i**b*j**c for (a, b, c), v in coeff.items())
    assert h == H(i+j, i*j) == 1000*(i*j-i-j-3-F(1, 8000))**2 + D(i+j)
    assert h < 0
    print((i, j), h)
half = F(13, 2)
for f, sample in [(D, (-22, 6, half, 7, 8)), (E, (-6, -2, 0, 6, half))]:
    vals = [f(s) for s in sample]
    assert all((-1)**i*v > 0 for i, v in enumerate(vals))
    print(f.__name__, [str(v) for v in vals])
print("Boundary positive. Four negative samples. Each auxiliary quartic has four distinct real roots.")

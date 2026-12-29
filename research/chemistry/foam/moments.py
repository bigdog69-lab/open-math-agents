"""Separate cross-check using monomial moments and python-flint."""
import json
import math
from fractions import Fraction as Q
from pathlib import Path
from flint import fmpz_mpoly_ctx

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

data = json.loads(Path(__file__).with_name("coeff16.json").read_text())
scale = 10**10
assert data['denominator'] == scale and data['degree'] == 16
ctx = fmpz_mpoly_ctx.get(("u", "v"))
u, v = ctx.gens()
f = 0*u
H = scale//2*u
i1 = iter(data["primal"])
i2 = iter(data["dual"])
for i in range(17):
    for j in range(17-i):
        k = 16-i-j
        c = math.factorial(16)//(math.factorial(i)*math.factorial(j)*math.factorial(k))
        w = c*u**i*v**j*(1-u-v)**k
        if j:
            f += next(i1)*w
        if i*k:
            H += next(i2)*w
assert list(i1) == list(i2) == []

def integral(p):
    n = int(p.total_degree())+2
    m = math.factorial(n)
    return Q(sum(int(c)*math.factorial(i)*math.factorial(j)*(m//math.factorial(i+j+2))
                 for (i,j),c in p.to_dict().items()), m)


def bernstein_check(p, low, high):
    # Homogenize in u, v, 1-u-v to degree 26.
    B = {}
    w = 26
    fac = [math.factorial(i) for i in range(w+1)]
    def coeff(n, i, j):
        return fac[n]//(fac[i]*fac[j]*fac[n-i-j])
    for (i,j),c in p.to_dict().items():
        k = w-i-j
        assert k >= 0
        for a in range(k+1):
            for b in range(k-a+1):
                t = (i+a,j+b)
                B[t] = B.get(t,0) + int(c)*coeff(k,a,b)
    for i in range(w+1):
        for j in range(w-i+1):
            assert low <= Q(B.get((i,j),0),scale*coeff(w,i,j)) <= high


def radical(z, centre, side):
    # Same order of approximation, distinct centres and exact monomial integration.
    b = (scale * centre.numerator)**2
    t = centre.denominator**2*z - b
    coeff = centre
    out = coeff/2
    power = 1+0*u
    for i in range(1, 11 if side < 0 else 10):
        power *= t
        coeff *= Q(3-2*i, 2*i*b)
        if i == 10:
            assert coeff < 0
            coeff *= Q(4, 3)
        out += coeff * integral(power)
    return out


fu = f.derivative(0)
fv = f.derivative(1)
a = H.derivative(1)
p = H.derivative(0)-a
bernstein_check(f, Q(-1,50), Q(1,50))
for b in [fu, fv]:
    bernstein_check(b, Q(-1,20), Q(1,20))
bernstein_check(a, Q(-21,100), Q(21,100))
bernstein_check(p, Q(49,100), Q(59,100))
edge = sum(Q(int(c)*math.factorial(i)*math.factorial(j),math.factorial(i+j+1)*scale)
           for (i,j),c in f.to_dict().items())
M = 2*scale**2+(scale-4*fv)**2+32*(fu-fv)**2
A = 3+24*edge+12*radical(M,Q(169,100),1)
assert 0 < A**3 < 16*Q(53062760204,10**10)**3
print("PASS   monomial upper bound", flush=True)
r = Q(119,100)
assert Q(3,4)*r*r <= 2-2*Q(59,100)**2-Q(21,100)**2
assert 2-2*Q(49,100)**2 <= Q(5,4)*r*r
M = 2*scale**2-2*p*p-a*a
L = 3+12*(integral(p)/scale+radical(M,r,-1))
assert 16*Q(53062760195,10**10)**3 < L**3 < A**3
print("PASS   monomial sector lower bound", flush=True)

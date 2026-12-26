"""Second certificate checker for the 441/500 estimate.

Arb encloses the closed-form angular average and derivative at rational
knots. Each radius cell gets one certified lower bound for the tail.
The C++ verifier consumes these tables over standard input only.
"""
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from flint import arb, ctx

ctx.prec = 168
S = 2**42
A = 8192
G = 16384
q = Q(441, 500)**6
tau = Q(9, 64)
root = Path(__file__).resolve().parent


def ball(x):
    return arb(x.numerator) / x.denominator


def floor_lower(x):
    a = int(x.lower().floor().unique_fmpz()) - 1
    if not a < x:
        raise ArithmeticError("round down")
    return a


def price_and_controls():
    top, *rings = [tuple(map(int, line.split())) for line in
                   (root / "rings.txt").read_text().splitlines()]
    d, r, f, j = top
    mult, bend = Q(f, 2**36), Q(j, 2**36)
    if (d, r) != (8820, 25000) or not 0 < len(rings) <= 384:
        raise ValueError("parameter mismatch")
    if not (abs(mult-tau) <= Q(1,128) and 0 <= bend <= Q(3,1000)):
        raise ValueError("multipliers")
    if not (Q(441,500)**6 < Q(12,25) and
            1-6*mult-18*bend > 0 and 2-(1-tau)**-3-18*bend > 0):
        raise ValueError("threshold comparison")
    w0 = Q(13,4)
    if not abs(mult-tau)+(tau**2/(2*w0))*(1-tau/w0)**-8+bend/w0 < Q(1,64):
        raise ValueError("exterior")
    def gauge(v):
        return max(0, min(1, max(1-2*v, Q(4,3)-4*v)))
    total = Q(0)
    for h,a,w in rings:
        if min(h,a) < 0 or max(h,a)>4*2**20 or not 0<w<=2**36:
            raise ValueError("invalid ring")
        s,z = Q(h,2**20),Q(a,2**20)
        total += Q(w,2**36)*(1-sum(gauge(s**2+(z-e)**2) for e in [Q(1,2),-Q(1,2)]))
    # Integrating each truncated parabola in 3D gives 8*pi*c^(5/2)/15.
    knots = [(2,arb(1)/2),(2,arb(1)/6),(-4,arb(1)/12)]
    mass = sum(w*c*c*c.sqrt() for w,c in knots) * 8/15
    cost = ball(q*(4*Q(2,5)**3/3 + 6*Q(2,5)**4/64))/mass
    budget = 1-q+3*q**2/4+(mult+2*bend)*(12-6*q)
    slack = ball(budget-total)-cost
    if not slack > 0:
        raise ValueError("budget")
    print("Verified cost margin", slack, flush=True)
    return f,j,rings,mass,knots


def data():
    f,j,rings,mass,knots = price_and_controls()
    yield f"{len(rings)} {f} {j} {S*q.numerator//q.denominator}"
    for h,a,w in rings:
        yield f"{h} {a} {w}"
    pi = arb.pi()
    for k in range(2*A+1):
        x = arb(k)/A
        d = (1-x).acos()/pi
        val = (x-1)*d + (x*(2-x)).sqrt()/pi
        v, slope = floor_lower(S*val), floor_lower(S*d)
        if not (v+3 > S*val and slope+3 > S*d):
            raise ArithmeticError("angle width")
        yield f"{max(0,v)} {max(0,slope)}"
    # For all r in [i/G,(i+1)/G] integrate the common portion of the kernel.
    for i in range(G,5*G):
        lo,hi = arb(i)/G,arb(i+1)/G
        y = arb(5)/2-lo
        area = moment = arb(0)
        for w,c in knots:
            if y>=c.sqrt():
                continue
            z = y.max(-c.sqrt())
            # H(t) is w/2 * (c-t^2)^2 between the two roots.
            area += w*(c*c*(c.sqrt()-z)/2-c*(c*c.sqrt()-z**3)/3+
                       (c*c*c.sqrt()-z**5)/10)
            moment += w*(c-z*z)**3/12
        if not area > 1/arb(S):
            yield "0"
            continue
        avg = hi + moment/area
        lower = ball(q)*area*(avg+arb(6)/64)/(mass*hi*avg**6)
        yield str(max(0,floor_lower(S*lower)))


if __name__ == "__main__":
    payload = "\n".join(data()) + "\n"
    with TemporaryDirectory() as name:
        exe = Path(name)/"meridian"
        subprocess.run(["c++","-O3","-std=c++20","-Wall","-Wextra",
                        "-fsanitize=signed-integer-overflow",
                        "-fno-sanitize-recover=all",str(root/"independent.cpp"),"-o",str(exe)],
                       check=True)
        subprocess.run([exe], text=True, input=payload, check=True)

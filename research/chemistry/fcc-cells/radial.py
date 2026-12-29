"""Interval checks for the FCC construction in the accompanying note.
Requires Python 3 with python-flint and assertions on.
"""
from flint import arb, ctx

if not __debug__:
    raise SystemExit("Please run with assertions enabled.")
ctx.prec = 240
r = arb(2).sqrt()
c = r/2
alpha = arb(3).sqrt()/2-c
half = arb(1)/2
B = 1-c
assert 0 < B < arb("0.30")
assert 0 < alpha < arb("0.16")
# For 0 < b <= B, t = L(b) is the larger root and always exceeds B.
def join(b):
    return (half+(half**2-4*alpha*b/r).sqrt())/2
assert join(B)>arb("0.4")>B


def values(b):
    C = alpha*b
    a, h = r*C, 2*C
    ell = join(b)
    w = 1-ell
    psi = (half-w**2).sqrt()
    def data(t):
        u = t-a
        assert u>h>0
        R = (u**2-h**2).sqrt()
        return u, R
    u0,R0 = data(b)
    u1,R1 = data(ell)
    logdiff = ((u1+R1)/(u0+R0)).log()
    gap = psi-(R1-R0+2*a*logdiff)
    J = c*(u1*R1-u0*R0-h**2*logdiff)/2
    angle = ((w-psi)/(w+psi)).atan()
    obstacle = 8*r*(5*angle/4+(1+w/2)*psi-arb(5)/8)
    value = 4*b**2+16*(J+ell*r*w*psi)+obstacle
    return gap, ell, 4*value


def enclose():
    # The paper proves that gap(b)/b is strictly increasing.
    L,R = arb("0.07"),arb("0.09")
    assert values(L)[0]<0<values(R)[0]
    for _ in range(113):
        m = (L+R)/2
        v = values(m)[0]
        if v<0:
            L = m
        else:
            assert v>0
            R = m
    assert values(L)[0]<0<values(R)[0]
    b = L.union(R)
    gap, ell, area = values(b)
    assert gap.contains(0)
    assert 0<b<B<ell<half
    return b,ell,area


b,ell,area = enclose()
print("b",b)
print("L",ell)
print("full area",area)
print("threshold volume", (area**3/(36*arb.pi())).sqrt())
print("longest reduced column", ((area**3/(36*arb.pi())+16)/12).sqrt())
print("flat",12*r)
print("two straight pieces",(1+3*arb(13).sqrt()+9*arb(221).sqrt()+89*r)/16)
assert arb("16.96311334329031070975") < area < arb("16.96311334329031070976")
assert (1+3*arb(13).sqrt()+9*arb(221).sqrt()+89*r)/16 < arb("16.96726748")
print("PASS  enclosures for the single-profile minimum and the two-segment example")

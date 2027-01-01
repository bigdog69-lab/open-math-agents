"""Audit the rational constants and enclosures in TwoEllipsoids.pdf."""
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions to run this proof")

S = 10**32
def lo(x):
    assert isinstance(x,F) and x >= 0
    return F(isqrt(x.numerator*S*S//x.denominator),S)


def hi(x):
    return lo(x)+F(1,S)


def root():
    # The polynomial decreases through zero at the narrow-axis contribution.
    def p(x):
        return 1-2*x-2*x*x-12*x**3+6*x**4
    x = F("0.29027990870092890595361441")
    y = x+F(1,10**26)
    assert p(x)>0>p(y)
    assert p(x)==(1-3*x*x)*(1-x)**2-9*x*x*(2*x-x*x)
    v = F(3,4)
    a,A = lo(v*(1-3*y*y)),hi(v*(1-3*x*x))
    b,B = lo(v*(2*x-x*x)),hi(v*(2*y-y*y))
    assert F(".67935")<(a+b)/2<(A+B)/2<F(".67936")
    assert F(".06925")<(a-B)/2<(A-b)/2<F(".06926")

    def atan(r,n):
        return sum((-1)**i*r**(2*i+1)/(2*i+1) for i in range(n))
    # Machin's identity, with alternating Taylor bounds.
    pL = 16*atan(F(1,5),22)-4*atan(F(1,239),7)
    pU = 16*atan(F(1,5),23)-4*atan(F(1,239),8)
    assert F(".770731577660887016")<pL/(3*(A+B))
    assert pL < pU and pU/(3*(a+b))<F(".770731577660887017")
    print("PASS. Contact height, asymmetric slice and density.")


def lattice():
    d = F("1.359")
    r = F(17,18)
    assert (2*F(".67936")) < d and d*d < F("1.848") < 2
    assert 1/(2*r)+r**2*d**2/4 < 1
    assert 7*d/(8*lo(F(3))) < F(".687") < F(3,4)
    # In the reduced triangle, 0 <= u,v,w and their sum is below .176.
    b = F(".911")
    e = F(".176")
    assert 1-2*lo(1-b*b)<e
    assert hi(4*b*b/3)<F("1.053")
    assert b*b+F(1,4)<F("1.081")
    assert lo(1-b*b)>F(".412")
    assert 2*(F("1.053")+F("1.081"))-2*F(".412")-3<1
    # Same and nonadjacent triangle cases.
    assert F(3,2)*(1+e)**2+2*b*b < F("1.96")**2
    assert F(9,2)*(1-e/3)**2+F(3,2) > F("2.24")**2
    print("PASS. Transference and reduced planar bases.")


def local():
    h,H = F(".67935"),F(".67936")
    j,J = F(".06925"),F(".06926")
    zero,e = F(0),F(".176")
    v = F(3,4)
    r,R = F(".039"),F(".100")
    def den(s):
        return v+s/2-s*s/4
    def k(t,s=zero):
        return lo(1-t*t/den(s))
    def K(t,s=zero):
        return hi(1-t*t/den(s))
    def disk(t):
        return min(k(t,s)/hi(1+s) for s in (zero,e))
    def radius(t):
        return disk(H+t)+disk(H-t)/hi(F(3))
    assert radius(F(".102"))>F(".84")>hi(F(".82")**2+F(".18")**2)
    assert radius(J)>F(".895")>hi(F(".885")**2+F(".115")**2)
    assert radius(zero)>F(".96")
    # Bounds for the two axial contributions and their chords in s.
    n,m = F(".436"),F(".673")
    gn,gm = F(".321"),F(".162")
    assert k(H+R)>n and k(H-R)>F(".74")
    assert k(H-r)>m
    assert K(h+r)<F(".559")
    assert K(h+r,e)<F(".616") and K(h-R)<F(".744")
    assert (k(h+r,e)-K(h+r))/e>gn
    assert (k(h-R,e)-K(h-R))/e>gm
    assert (gn-F(".616")/3)/hi(F(3))>F(".066")
    assert (gn+n/6)/hi(F(3))>F(".227")
    assert gm/hi(1+e)>F(".149")
    assert F(".149")-F(".744")/2 == -F(".223")
    assert (1/(lo(F(3))*n**3)+1/m**3)/v<14
    # Transverse error when 4/5 and 1/5 of a displacement are allocated.
    l,L = F(".8"),F(".2")
    p = F(".18")
    c = F(".65")
    assert l/(3-e)<F(".29")
    cn = l*l*(1+e)/(lo(3-e)*(n+lo(n*n-(1+e)*(l*p)**2)))
    cm = L*L*(3+2*e)/(m+lo(m*m-(3+2*e)*(L*p)**2))
    assert cn+cm<F(".632")<c
    assert F(".066")-p*F(".29")>0 and F(".149")-p*L>0
    assert F(".227")>F(".223")
    z = F(".018")
    assert 2*c*F(".115")**2 < z
    assert (F(".115")+z)/(2*j) < 1
    # Tilt absorption.
    step = F(".03")
    w = F(".169")
    assert j-step>r and J+step<R and 2*J+step<w
    assert c*(z+2*w)<1
    assert c*w*w+7*step*step < step
    print("PASS. Disk bounds, axial gains, transverse errors and tilt.")


if __name__ == "__main__":
    root()
    lattice()
    local()

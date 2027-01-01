"""Box proof of the section lemma in TwoEllipsoids.pdf. Python 3.10+.

A point in a box has heights a <= b and z = 1/L. All endpoints are
fractions. The program uses a sufficient cover test or the adjacent
triangle lemma on every terminal box. It stops with an exception if
any box remains unproved. No files or third-party packages are needed.
"""

from collections import Counter
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Enable assertions to run this proof")

one = F(1)
half = one / 2
h = F("0.67936")
total = F("2.718")
precision = 10**16
levels = [F(i, 1000) for i in (540, 350, 240, 600, 475, 425, 645,
                               715, 570, 620, 300, 200, 150, 750, 520)]
slopes = [F(i, 1000) for i in (75, 50, 30, 100, 150, 180, 15)]


def low(x):
    """Lower bound for the square root, rounded down on a fixed grid."""
    assert isinstance(x, F) and x >= 0
    return F(isqrt(x.numerator * precision**2 // x.denominator), precision)


def high(x):
    return low(x) + one / precision


def factor(a, A, t):
    """Enclose sqrt(w^2 - t^2) / w^2 for a <= w <= A."""
    assert 0 < t < a <= A
    edge = (a, A)
    c = min(low(w*w - t*t) / (w*w) for w in edge)
    C = max(high(w*w - t*t) / (w*w) for w in edge)
    if a*a <= 2*t*t <= A*A:
        C = max(C, half / t)
    assert 0 < c <= C
    return c, C


def basic(m, g):
    """If the squared minimum is >= m and the area factor >= g."""
    assert m > 0 and g > 0
    return 2*m > 1 or 4*m > 1 + (m/g)**2


def balanced(m, G):
    """Use the reduced angle when the area factor is at most G."""
    if G >= m:
        return False
    k = low(1 - (G/m)**2)
    if k > half:
        return True  # inconsistent with planar reduction
    return 2*m * min((1-k)*(1+k)**2, F(9,8)) > 1


def along_row(a, A, b, B, c, d, r, u, v, g):
    """Test a lattice row using two different splits of the height."""
    if g <= half:
        return False
    # Failure of basic forces a strict upper bound on the squared minimum.
    ceiling = 2*g / (2*g + low(4*g*g - 1)) * half
    # This is an upper bound for the smaller root of s^2/g^2 - 4s + 1.
    assert ceiling >= F(1,4)
    if u + v >= ceiling:
        return False
    X = high((ceiling-v)/u)
    Y = high((ceiling-u)/v)
    W = ceiling / (2*low(u*v))
    assert X >= 1 and Y >= 1 and W >= 1
    # 1/X <= y/x <= Y. Maximize a*y/x + b*x/y at endpoints.
    Z = max(A/X + B*X, A*Y + B/Y)
    if Z*r >= 1:
        return False
    shear = low(1/r**2 - Z**2) / W

    def span(a, c, X, s):
        # Minimum of a*sqrt(c^2*x^2 - s^2)/x^2 on [1,X].
        return min(a*low(c*c*x*x-s*s)/(x*x) for x in (one, X))

    for eps in slopes:
        if min(c,d) <= half + eps:
            continue
        length = shear*eps
        for s in (half-eps, half+eps):
            length += (span(a,c,X,s) + span(b,d,Y,s))/2
        if length > 1:
            return True
    return False


def test(a,A,b,B,l,r,t):
    # The two slice coordinates sum to 2h.
    if t >= a or 2*h-t >= b:
        return None
    c,C = factor(a,A,t)
    d,D = factor(b,B,2*h-t)
    u = (c*c + 2*c*d*b*l)/4
    v = (d*d + 2*c*d*a*l)/4
    m = u+v
    g = (a*c*c + b*d*d + c*d/r)/4
    if basic(m,g):
        return "rounding"
    if l > 0 and balanced(m, (A*C*C+B*D*D+C*D/l)/4):
        return "angle"
    if r < F(1,5) and along_row(a,A,b,B,c,d,r,u,v,g):
        return "row"
    return None


def verify():
    # a,b >= sqrt(3)/2, a+b <= 2.718, L >= 2 sqrt(a b).
    bottom = F("0.86602")
    top = F("0.578")
    assert 4*bottom**2 < 3 and 3*top**2 > 1
    todo = [(bottom, total/2, bottom, total-bottom, F(0), top)]
    counts = Counter()
    while todo:
        a,A,b,B,l,r = todo.pop()
        b = max(a,b)
        B = min(B,total-a)
        A = min(A,B,total-b)
        if a>A or b>B or 4*a*b*l*l>1:
            counts["empty"] += 1
            continue
        r = min(r, high(1/(4*a*b)))
        assert 0 <= l <= r and r > 0
        if B <= F("0.911") and F("2.24")*l >= 1 and F("1.96")*r <= 1:
            counts["adjacent"] += 1
            continue
        for t in [h] + levels:
            label = test(a,A,b,B,l,r,t)
            if label:
                counts[label] += 1
                break
        else:
            # Split the longest interval into two closed subintervals.
            box = [a,A,b,B,l,r]
            size,i = max((box[i+1]-box[i],i) for i in (0,2,4))
            assert size > F(1,10**6), ("unresolved box",box)
            mid = (box[i]+box[i+1])/2
            for j in (i,i+1):
                nxt = box.copy()
                nxt[j] = mid
                todo.append(nxt)
            counts["splits"] += 1
    assert sum(counts.values()) == 2*counts["splits"]+1
    print("PASS. All parameter boxes resolved.")
    for key in sorted(counts):
        print(key, counts[key])


if __name__ == "__main__":
    verify()

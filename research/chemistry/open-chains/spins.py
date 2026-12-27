"""Certificates for one or two rotations of a flat chain, supplementary to Chains.lean.

Angles in integer degrees, lengths positive integers (rescale rationals).
Fixed-point intervals round outwards. A rejected test is inconclusive.
No dependencies outside the Python standard library.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache


S = 10**24


@dataclass(frozen=True)
class Box:
    lo: int
    hi: int

    def __add__(self, other):
        b = box(other)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) + (-self)

    def __mul__(self, other):
        b = box(other)
        v = [a * u for a in (self.lo, self.hi) for u in (b.lo, b.hi)]
        return Box(min(v) // S, -(-max(v) // S))

    __rmul__ = __mul__

    def __truediv__(self, n):
        if type(n) is not int or n <= 0:
            raise ValueError("positive integer denominator required")
        return Box(self.lo // n, -(-self.hi // n))


def box(t):
    if isinstance(t, Box):
        return t
    if type(t) is not int:
        raise TypeError("integer expected")
    return Box(S * t, S * t)


def arctan_reciprocal(n):
    a = sum(Q((-1)**k, (2*k+1) * n**(2*k+1)) for k in range(20))
    b = a + Q(1, 41 * n**41)
    return Box((S*a) // 1, -((-S*b) // 1))


PI = 16*arctan_reciprocal(5) - 4*arctan_reciprocal(239)


@lru_cache(maxsize=None)
def sine(degrees):
    d = degrees % 360
    if d >= 180:
        return -sine(d-180)
    if d > 90:
        return sine(180-d)
    x = d * PI / 180
    term = x
    partial = x
    for k in range(1, 20):
        term = -term * x * x / (2*k * (2*k+1))
        partial += term
    # 20 terms, so the next one is positive. Alternating decreasing tail.
    return Box(partial.lo, (partial - term * x * x / (40*41)).hi)


def cosine(degrees):
    return sine(90-degrees)


def turn(e):
    return 1 if e == '+' else -1


def check_input(angles, lengths, signs):
    if len(lengths) < 2 or len(angles) != len(lengths)-1 or len(signs) != len(angles):
        raise ValueError("length mismatch")
    if not all(type(x) is int and x > 0 for x in lengths):
        raise ValueError("positive integer lengths needed")
    if not all(type(x) is int and 0 < x <= 180 for x in angles):
        raise ValueError("angles in 1..180 needed")
    if set(signs) - {'+', '-'}:
        raise ValueError("use only '+' or '-'")


def planar(angles, lengths, signs, axis):
    """Orient edge 'axis' east and put its end at the origin."""
    check_input(angles, lengths, signs)
    if not 0 <= axis < len(lengths):
        raise IndexError(axis)
    dirs = [0]
    for d, e in zip(angles, signs):
        dirs.append(dirs[-1] + turn(e)*(180-d))
    dirs = [d - dirs[axis] for d in dirs]
    p = [(box(0), box(0))]
    for length, d in zip(lengths, dirs):
        x, y = p[-1]
        p.append((x + length*cosine(d), y + length*sine(d)))
    x0, y0 = p[axis+1]
    return [(x-x0, y-y0) for x,y in p], dirs


def side(a, b, c):
    x, y = a
    return (b[0]-x)*(c[1]-y) - (b[1]-y)*(c[0]-x)


def separated(a, b, c, d):
    for i in (0, 1):
        if max(a[i].hi, b[i].hi) < min(c[i].lo, d[i].lo):
            return True
        if max(c[i].hi, d[i].hi) < min(a[i].lo, b[i].lo):
            return True
    return ((side(a,b,c)*side(a,b,d)).lo > 0 or
            (side(c,d,a)*side(c,d,b)).lo > 0)


def simple(p):
    edges = list(zip(p, p[1:]))
    return all(separated(a,b,c,d) for i,(a,b) in enumerate(edges)
               for c,d in edges[i+2:])


def flip(signs, axis):
    return signs[:axis] + signs[axis:].translate(str.maketrans('+-', '-+'))


def single(angles, lengths, signs, axis):
    """A rigid half-turn of the part following the axis edge."""
    return all(simple(planar(angles, lengths, s, axis)[0])
               for s in (signs, flip(signs, axis)))


def double(angles, lengths, signs, axis, numerator, denominator, sense):
    """Flip turn 0 and all turns >= axis. Check z-(numerator/denominator)*x."""
    p, dirs = planar(angles, lengths, signs, axis)
    if not 2 <= axis < len(angles) or angles[0] == 180:
        raise ValueError("need separate axes and a genuine first bend")
    if type(numerator) is not int or type(denominator) is not int or denominator <= 0:
        raise ValueError("use a rational slope")
    if type(sense) is not int or sense not in (-1,1):
        raise ValueError("sense must be +1 or -1")
    end = flip(signs, axis)
    end = ('+' if signs[0] == '-' else '-') + end[1:]
    if not simple(p) or not simple(planar(angles, lengths, end, axis)[0]):
        return None
    # First edge held at a quarter turn above the original plane.
    base = p[1][0]
    tip = base + lengths[0]*cosine(angles[0])*cosine(dirs[1])
    top = lengths[0]*sine(angles[0])
    lower = min((-numerator*base).lo, (denominator*top - numerator*tip).lo)
    # Bounds on all suffix vertices for every angle of the moving half-turn.
    upper = max(max(0, (denominator*sense*y).hi) - (numerator*x).lo
                for x,y in p[axis+1:])
    if lower <= upper:
        return None
    return Q(upper, S*denominator), Q(lower, S*denominator)


def verify():
    if not single([12,69,5,34,7], [19,5,8,2,12,33], '-++--', 2):
        raise ArithmeticError("first single spin")
    if not single([3,33,8,58,12], [31,3,22,27,4,53], '-+++-', 3):
        raise ArithmeticError("second single spin")
    z, L = [9,33,14,67,6], [49,11,1,3,1,27]
    result = double(z, L, '++-+-', 3, 3, 25, 1)
    if result is None or not (result[0] < 1 < Q(7,5) < result[1]):
        raise ArithmeticError("two spins")
    if double(z, L, '++-+-', 3, 3, 25, -1) is not None:
        raise ArithmeticError("wrong sense test")
    p = planar(z, L, '++--+', 3)[0]
    a, b = p[:2]
    c, d = p[-2:]
    if ((side(a,b,c)*side(a,b,d)).hi >= 0 or (side(c,d,a)*side(c,d,b)).hi >= 0
            or single(z, L, '++-+-', 3)):
        raise ArithmeticError("intermediate crossing not verified")
    print("Both single spins verified.")
    print("Double spin verified. During the middle stage, z - 3x/25")
    print("is below 1 on the suffix and above 7/5 on the first edge.")


if __name__ == '__main__':
    verify()


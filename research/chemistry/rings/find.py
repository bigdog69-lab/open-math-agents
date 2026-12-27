"""Find a moving projection directly from two planar drawings.

Exact arithmetic over the rationals and one positive square root per candidate.
All angles, the metric criterion and the collision test use exact comparisons.
See paper.pdf for the precise scope of the search.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering
from math import isqrt
import argparse
import json
import sys

from sweep import (check_decoded, cross, dot, endpoints, independent_marks,
                   sub, vector)


@total_ordering
@dataclass(frozen=True, eq=False)
class R:
    """a+b sqrt(d), with d positive and nonsquare in Q."""
    a: F
    b: F
    d: F

    def pair(self, x):
        if isinstance(x, R):
            if x.d != self.d:
                raise ArithmeticError("incompatible quadratic fields")
            return x.a, x.b
        return F(x), F(0)

    def __add__(self, x):
        u, v = self.pair(x)
        return R(self.a + u, self.b + v, self.d)

    __radd__ = __add__

    def __neg__(self):
        return R(-self.a, -self.b, self.d)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return x + (-self)

    def __mul__(self, x):
        u, v = self.pair(x)
        return R(self.a*u + self.b*v*self.d, self.a*v + self.b*u, self.d)

    __rmul__ = __mul__

    def inverse(self):
        n = self.a*self.a - self.b*self.b*self.d
        return R(self.a/n, -self.b/n, self.d)

    def __truediv__(self, x):
        if isinstance(x, R):
            return self * x.inverse()
        return self * (1 / F(x))

    def __rtruediv__(self, x):
        return x * self.inverse()

    def __bool__(self):
        return bool(self.a or self.b)

    def __eq__(self, x):
        return (self.a, self.b) == self.pair(x)

    def __lt__(self, x):
        u = x - self
        if not u.a or not u.b or u.a*u.b > 0:
            return u.a + u.b > 0
        return (u.a*u.a > u.d*u.b*u.b) == (u.a > 0)

    def __str__(self):
        if not self.b:
            return str(self.a)
        return f"({self.a})+({self.b})*sqrt({self.d})"


def root(x):
    """Return the nonnegative square root of a rational."""
    y = F(isqrt(x.numerator), isqrt(x.denominator))
    return y if y*y == x else R(F(0), F(1), x)


ONE = (F(1), F(0))
I = (F(0), F(1))


def prod(z, w):
    x, y = z
    u, v = w
    return (x*u-y*v, x*v+y*u)


def conj(z):
    return (z[0], -z[1])


def neg(z):
    return (-z[0], -z[1])


def div(z, w):
    a, b = prod(z, conj(w))
    d = dot(w, w)
    return (a/d, b/d)


def unit_root(z):
    """One square root of a complex number on the unit circle."""
    if z == neg(ONE):
        return I
    u = root((1+z[0])/2)
    return (u, z[1]/(2*u))


def normal(s):
    return I if s == ONE else sub(ONE, s)


def corner_maps(v, w):
    """Skip straight corners, which transmit the adjacent edge directions."""
    rotations, mirrors = [], []
    for i in range(len(v)):
        a, b = sub(v[i], v[i-1]), sub(v[(i+1) % len(v)], v[i])
        u, z = sub(w[i], w[i-1]), sub(w[(i+1) % len(v)], w[i])
        if not cross(a, b):
            continue
        if cross(a, b)*cross(u, z) > 0:
            maps, g = rotations, div(u, a)
            assert prod(g, b) == z
        else:
            maps, g = mirrors, div(u, conj(a))
            assert prod(g, conj(b)) == z
        if g not in maps:
            maps.append(g)
    return rotations, mirrors


def phase(z):
    return div(z, conj(z))


def directions(r, s, t):
    """Generate all four-map choices, or samples if t is unspecified."""
    d = normal(s)
    if t is None:
        choices = [ONE, I, neg(ONE), neg(I), (F(3, 5), F(4, 5)), (F(4, 5), F(-3, 5))]
        choices += [unit_root(div(prod(s, s), r))]
        choices += [neg(choices[-1])]
    else:
        a = unit_root(div(prod(s, t), r))
        choices = [a, neg(a)]
    for a in choices:
        b = prod(r, a)
        if neg(s) == a or neg(s) == b:
            continue
        A = div(sub(d, prod(b, conj(d))), sub(ONE, r))
        B = sub(A, d)
        assert cross(A, B) and phase(A) == a and phase(B) == b
        assert neg(phase(sub(A, B))) == s
        assert t is None or div(prod(a, b), s) == t
        yield A, B


def common(v, w, s):
    """Shared projection onto the reflection axis, with a parallel frame."""
    A = normal(s)
    tags = []
    for u, z in zip(v, w, strict=True):
        h = dot(sub(u, z), A)/2
        tags.append(((u[0]+z[0])/2, (u[1]+z[1])/2, h, h))
    return A, neg(A), tags


def chart(A, B, tags, v, w):
    """Verify the endpoint formulas before running the independent sweep tests."""
    for (x, y, p, q), u, z in zip(tags, v, w, strict=True):
        for value, direction, target in [(p, A, u), (q, B, z)]:
            h = value / dot(direction, direction)
            if (x+h*direction[0], y+h*direction[1]) != target:
                raise ArithmeticError("incorrect reconstruction")
    return check_decoded(A, B, tags, v, w)


def search(data, every=False):
    if not isinstance(data, dict):
        raise ValueError("expected an object with start and end drawings")
    v, w = ([vector(x, 2) for x in data[key]] for key in ("start", "end"))
    endpoints(v, w)
    v = [sub(x, v[0]) for x in v]
    w = [sub(x, w[0]) for x in w]
    rotations, mirrors = corner_maps(v, w)
    n, m = len(rotations), len(mirrors)
    info = dict(rotations=rotations, reflections=mirrors)
    if max(n, m) > 2:
        return dict(status="no metric fit", reason="too many corner maps", **info)
    if n == m == 2 and rotations[0] == neg(rotations[1]) and mirrors[0] == neg(mirrors[1]):
        return dict(status="no metric fit", reason="two opposite pairs", **info)
    tested, joined, first, collision = 0, 0, None, None
    for reflected in [False, True]:
        end = [conj(y) for y in w] if reflected else w
        rots, refs = corner_maps(v, end)
        if not rots or len(rots) < len(refs):
            continue
        for base in rots:
            # Postcompose the second drawing by a rotation to make one map the identity.
            z = [div(y, base) for y in end]
            rf = [div(y, base) for y in refs]
            if len(rots) == 1:
                A, B, marks = common(v, z, rf[0] if rf else ONE)
                candidates = [(A, B, marks)]
            else:
                r = div(next(y for y in rots if y != base), base)
                candidates = []
                for i, s in enumerate(rf):
                    t = rf[1-i] if len(rf) == 2 else None
                    for A, B in directions(r, s, t):
                        candidates.append((A, B, independent_marks(A, B, v, z)))
            for A, B, marks in candidates:
                result = chart(A, B, marks, v, z)
                tested += 1
                found = dict(conjugate_end=reflected, divide_end_by=base,
                             certificate=dict(A=A, B=B, marks=marks, start=v, end=z))
                if result["status"] == "joined":
                    joined += 1
                    if first is None:
                        first = found
                    if not every:
                        break
                elif collision is None:
                    collision = dict(result, **found)
            if first and not every:
                break
        if first and not every:
            break
    if not tested:
        raise ArithmeticError("no candidate in an admissible case")
    info.update(tested=tested, joined=joined)
    if collision:
        info["example_collision"] = collision
    if first:
        return dict(status="joined", **first, **info)
    status = "all single sweeps collide" if n == m == 2 else "sampled sweeps collide"
    return dict(status=status, **info)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("path", help="JSON with start and end, or - for stdin")
    ap.add_argument("--all", action="store_true", help="continue after a successful sweep")
    args = ap.parse_args()
    try:
        if args.path == "-":
            data = json.load(sys.stdin)
        else:
            with open(args.path, encoding="utf-8") as f:
                data = json.load(f)
        result = search(data, every=args.all)
    except (ValueError, OSError, TypeError, KeyError, ZeroDivisionError) as exc:
        print(json.dumps(dict(status="invalid", reason=str(exc))))
        return 2
    print(json.dumps(result, default=str, indent=2))
    return 0 if result["status"] == "joined" else 1


if __name__ == "__main__":
    sys.exit(main())

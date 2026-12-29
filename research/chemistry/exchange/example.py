"""Exact check for the rank-three example in Projections.md. Python 3.9+.
Coordinates are unnormalized vectors in Z[omega], omega^2 + omega + 1 = 0.
Check the frame, scores and obstruction using integer and rational operations.
"""
from fractions import Fraction as F
from itertools import product

zero, one, w, w2 = (0, 0), (1, 0), (0, 1), (-1, -1)
phase = (one, w, w2)


def scale(c, u):
    return c * u[0], c * u[1]


def add(*us):
    return tuple(map(sum, zip(*us)))


def conj(u):
    a, b = u
    return a - b, -b


def mul(x, y):
    a, b = x
    c, d = y
    return a*c - b*d, a*d + b*c - b*d


def inner(x, y):
    return add(*(mul(conj(a), b) for a, b in zip(x, y)))


def n2(v):
    a, b = inner(v, v)
    assert b == 0 and a > 0
    return a


def overlap(u, v):
    x = inner(u, v)
    a, b = mul(x, conj(x))
    assert b == 0
    return F(a, n2(u)*n2(v))


def hesse():
    # The four mutually unbiased bases, followed by the Hesse SIC.
    for i in range(3):
        yield tuple(one if t == i else zero for t in range(3)), F(3, 20)
    for a, b in product(phase, repeat=2):
        yield (one, a, b), F(3, 20)
    for j in range(3):
        for a in phase:
            u = zero, one, scale(-1, a)
            yield u[j:] + u[:j], F(2, 15)


def rotate(v, c, s):
    # c^2+s^2=25. Normalization will remove the common factor of five.
    x, y, z = v
    return add(scale(c, x), scale(-s, y)), add(scale(s, x), scale(c, y)), scale(5, z)


def check():
    ray = [(rotate(v, c, s), p/3) for c, s in [(5, 0), (4, 3), (4, -3)]
           for v, p in hesse()]
    assert len(ray) == 63 and sum(p for v, p in ray) == 3
    # Split each ray into four identical copies, at four distinct sites.
    assert all(0 < p/4 <= F(1, 64) for v, p in ray)
    for i, j in product(range(3), repeat=2):
        value = add(*(scale(p/n2(v), mul(v[i], conj(v[j]))) for v, p in ray))
        assert value == (one if i == j else zero)
    for u, _ in ray:
        row = [(overlap(u, v), p) for v, p in ray]
        assert all(0 <= d <= 1 for d, _ in row)
        moments = tuple(sum(p*d**k for d, p in row) for k in range(4))
        assert moments == (3, 1, F(1, 2), F(3, 10))
        score = sum(p*(1+12*d+18*d**2+4*d**3) for d, p in row)
        assert score == F(126, 5) < F(507, 20)
    # The following three orthogonal pairs have the same two-plane.
    # Nonnegative unit Gram factors would require xy+xz <= 1+yz.
    pairs = [[ray[t+i][0] for i in (0, 1)] for t in (0, 21, 42)]
    for a in pairs:
        assert overlap(*a) == 0
        for b in pairs:
            assert sum(overlap(u, v) for u in a for v in b) == 2
    x, y, z = (a[0] for a in pairs)
    xy, xz, yz = overlap(x, y), overlap(x, z), overlap(y, z)
    assert (xy, xz, yz) == (F(16, 25), F(16, 25), F(49, 625))
    assert xy+xz-1-yz == F(126, 625) > 0
    print("Rank 3 on 252 sites. Every row has score 126/5 < 507/20.")
    print("The nonnegative Gram inequality fails by 126/625.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    check()

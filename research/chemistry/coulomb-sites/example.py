"""A six-site planar example with just two charges above a flat price.
Only Python integer arithmetic is needed.
"""
from itertools import combinations
from math import isqrt

if not __debug__:
    raise RuntimeError("Please run without -O.")

sites = ((-64, 0), (64, 0), (-153, 0), (153, 0), (0, 45), (0, -45))
prices = (0, 0, 1, 1, 0, 0)             # in units of 1/120
scale = 120 * 10**8
assert scale % 120 == 0


def interval(ids):
    """Lower and upper bounds after multiplying by scale."""
    lo = hi = sum(prices[i] for i in ids)*(scale//120)
    for i, j in combinations(ids, 2):
        d = sum((x-y)**2 for x, y in zip(sites[i], sites[j]))
        assert d > 0
        v = isqrt(scale**2 // d)
        assert v**2*d <= scale**2 < (v+1)**2*d
        lo += v
        hi += v if v**2*d == scale**2 else v+1
    return lo, hi


def run():
    levels = []
    for k in range(7):
        rows = [(interval(I), I) for I in combinations(range(6), k)]
        lo, hi = [min(t[j] for t, I in rows) for j in (0, 1)]
        levels.append((lo, hi))
        print(k, lo, hi, [I for (v, _), I in rows if v <= hi])
    lower = 2*levels[3][0] - levels[2][1] - levels[4][1]
    upper = 2*levels[3][1] - levels[2][0] - levels[4][0]
    assert 100000*lower > 3*scale
    print('Strict violation between', lower, '/', scale, 'and', upper, '/', scale)


if __name__ == '__main__':
    run()

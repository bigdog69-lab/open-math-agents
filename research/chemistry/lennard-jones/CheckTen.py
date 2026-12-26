"""Exact box proof for free Lennard-Jones configurations with at most ten particles.

All bounds in the precomputation are rational or square roots of rationals.
All inequalities used in the spatial subdivision are integer comparisons.
Run with Python 3.10 or later, with assertions enabled.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, floor, isqrt

W = 128
SCALE = 10**6
M = 8


def pressure(d):
    return 2 / d**12 - 1 / d**6


def ceil_sqrt(x):
    return isqrt((x.numerator-1) // x.denominator) + 1 if x else 0


def check_constants():
    assert Q(6, 13)**6 * Q(7, 26)**7 < Q(1, 10)**6
    assert Q(3, 2)**3 / Q(7, 2)**7 < Q(81, 1000)**3
    assert Q(5, 4)**6 > Q(26, 7) and Q(11, 10)**6 < 2
    assert Q(34, 25)**6 >= Q(130, 21)
    assert pressure(Q("0.95")) > Q(8, 16) + 16 * Q("0.95") / 10
    r = Q("1.45")
    assert (r**6 - 2) / r**13 < Q("0.08")
    for r in [Q("1.10"), Q("1.45")]:
        for t in [Q("1.10"), Q("1.45")]:
            assert (r-t)**2 + Q("0.4") * r * t < Q("0.95")**2


def verify(D, U):
    assert Q("0.95") <= D <= U and U**6 < 2
    assert (2 * D**2)**-3 < Q(1, 4)
    p = floor(SCALE * pressure(U))
    cap = ceil(SCALE * U / 10)
    slope = ceil(SCALE * Q("0.081") * U**2)
    incident = SCALE // 16
    assert incident * 16 == SCALE
    group = [ceil_sqrt((SCALE * U)**2 * (Q(s, 100) + Q(8, 1000) * s * (s-1)))
             for s in range(M + 1)]

    def force_ceiling(y):
        # y is a lower bound on the squared distance.
        if y < Q(25, 16):
            return cap
        return ceil_sqrt((SCALE * U)**2 * (y**3 - 2)**2 / y**13)

    b = []
    for i in range(W):
        u = (2 * D**2 * (1 + Q(i, W)))**-3
        b.append(ceil(SCALE * (u/2 - u**2)))
    g = [D * (1 + Q(i, W)) for i in range(2 * W - 1)]
    t = [force_ceiling(a*a) for a in g]
    rebates = []
    for convex in (True, False):
        for span in [Q(1, 8), Q(1, 4), Q(1, 2), Q(3, 4)]:
            delta = D**2 * (1 - span**2) / (2 if convex else 4)
            loss = [t[i] - force_ceiling(a*a + delta) for i, a in enumerate(g)]
            assert min(loss) >= 0
            threshold = ceil(W * (Q("1.36")/D - 1)) if convex else 0
            rebates.append((int(span * W), threshold, loss))

    @lru_cache(maxsize=150000)
    def row(x, other):
        # Select one subset of the opposite side for a variance estimate.
        saving = 0
        for i in range(len(other)-1):
            for j in range(i+2, len(other)+1):
                for span, threshold, loss in rebates:
                    if x + other[i] >= threshold and other[j-1] - other[i] <= span:
                        values = [loss[x+y] for y in other[i:j]]
                        saving = max(saving, sum(values) - max(values))
                        break
        return sum(t[x+y] for y in other) - saving

    def required(a, other, s):
        # Smallest integer k from 0 through W for which k/W as an upper
        # bound on the mean interior coordinate allows every cut.
        # W+1 is a sentinel for impossibility.
        need = 0
        ys = tuple(lo for lo, hi in other)
        common = sum(b[y] for y in ys)
        terms = [b[lo] + row(lo, ys) for lo, hi in a]
        for j in range(len(a)+1):
            prefix, suffix = a[:j], a[j:]
            remaining = W - sum(hi + 1 for lo, hi in prefix)
            if remaining <= 0:
                break
            demand = remaining * p - W * (common + sum(terms[j:]))
            for lo, hi in suffix:
                for k, _ in prefix:
                    demand -= W * cap if hi == W-1 else min(W*cap, slope*(hi+1-k))
            if demand <= 0:
                continue

            def possible(k):
                at_a = s * min(W * incident, slope * k)
                deep = s * sum(W*cap if hi == W-1 else min(W*cap, slope*(hi+1+k))
                               for lo, hi in suffix)
                return demand <= at_a + min(deep, len(suffix) * W * group[s])

            if not possible(W):
                return W+1
            upper = W
            while need < upper:
                mid = (need + upper) // 2
                if possible(mid):
                    upper = mid
                else:
                    need = mid + 1
        return need

    def width(a):
        return max((hi-lo for lo, hi in a), default=0)

    def children(a):
        i = next(k for k, (lo, hi) in enumerate(a) if hi-lo == width(a))
        mid = sum(a[i]) // 2
        yield tuple((lo, min(hi, mid) if k <= i else hi) for k, (lo, hi) in enumerate(a))
        yield tuple((max(lo, mid+1) if k >= i else lo, hi) for k, (lo, hi) in enumerate(a))

    roots = nodes = leaves = 0
    for l in range(M//2+1):
        for r in range(l, M+1-l):
            s = M-l-r
            roots += 1
            stack = [(((0, W-1),)*l, ((0, W-1),)*r)]
            while stack:
                a, other = stack.pop()
                nodes += 1
                x = required(a, other, s)
                if x > W:
                    leaves += 1
                    continue
                y = required(other, a, s)
                if y > W or x+y > W+1:
                    leaves += 1
                    continue
                if width(a) == width(other) == 0:
                    raise ValueError(('unresolved', D, U, l, r, s, a, other, x, y))
                if width(a) >= width(other):
                    stack.extend((child, other) for child in children(a))
                else:
                    stack.extend((a, child) for child in children(other))
    assert roots == 25 and 2 * leaves == nodes + roots
    print(f"[{D}, {U}] {roots} roots, {nodes} nodes, {leaves} excluded leaves", flush=True)
    return nodes, leaves


if __name__ == "__main__":
    check_constants()
    endpoints = list(map(Q, ("0.95", "0.97", "0.99", "1.001")))
    for left, right in zip(endpoints, endpoints[1:]):
        verify(left, right)

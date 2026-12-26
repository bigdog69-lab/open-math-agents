"""Check all interval boxes for the nine-particle argument using exact arithmetic."""
from fractions import Fraction as Q
from math import ceil, floor

W = 32
SCALE = 10000


def pressure(x):
    return 2 / x**12 - 1 / x**6


def force(x):
    return (x**6 - 2) / x**13


def verify(lower, upper):
    assert Q(97, 100) <= lower <= upper <= Q(1001, 1000)
    assert upper**6 < 2 and (2 * lower**2)**-3 < Q(1, 4)
    p = floor(SCALE * pressure(upper))
    cap = ceil(SCALE * upper / 10)
    b, t, c = [], [], []
    for i in range(W):
        u = (2 * lower**2 * (1 + Q(i, W)))**-3
        b.append(ceil(SCALE * (u / 2 - u**2)))
        c.append(ceil(SCALE * upper**2 * Q(9, 100) * Q(i+1, W)))
    for i in range(2 * W - 1):
        q = lower * (1 + Q(i, W))
        t.append(cap if q < Q(5, 4) else ceil(SCALE * upper * force(q)))

    def excludes(a, other, s):
        # a, other are sequences of inclusive (lo, hi) intervals.
        common = sum(b[k] for k, _ in other) + s * 625
        for j in range(len(a) + 1):
            shallow, deep = a[:j], a[j:]
            deficit = W - sum(hi + 1 for _, hi in shallow)
            if deficit <= 0:
                break
            cost = common
            for lo, hi in deep:
                cost += b[lo] + s * cap
                cost += sum(t[lo + k] for k, _ in other)
                cost += sum(cap if hi == W - 1 else c[hi - k] for k, _ in shallow)
            if W * cost < deficit * p:
                return True
        return False

    def split(side):
        widths = [hi - lo for lo, hi in side]
        i = widths.index(max(widths))
        lo, hi = side[i]
        if lo >= hi:
            raise ValueError("unresolved singleton")
        mid = (lo + hi) // 2
        small = [(a, min(b0, mid) if k <= i else b0)
                 for k, (a, b0) in enumerate(side)]
        large = [(max(a, mid + 1) if k >= i else a, b0)
                 for k, (a, b0) in enumerate(side)]
        return small, large

    def width(a):
        return max((hi - lo for lo, hi in a), default=0)

    roots = nodes = leaves = 0
    for left in range(4):
        for right in range(left, 8 - left):
            s = 7 - left - right
            roots += 1
            stack = [([(0, W - 1)] * left, [(0, W - 1)] * right)]
            while stack:
                a, other = stack.pop()
                nodes += 1
                if excludes(a, other, s) or excludes(other, a, s):
                    leaves += 1
                elif width(a) >= width(other):
                    stack.extend((child, other) for child in split(a))
                else:
                    stack.extend((a, child) for child in split(other))
    assert roots == 20 and 2 * leaves == nodes + roots
    print(f"[{lower}, {upper}] {roots} roots, {nodes} nodes, {leaves} excluded leaves")
    return nodes, leaves


if __name__ == "__main__":
    assert Q(6, 13)**6 * Q(7, 26)**7 < Q(1, 10)**6
    assert Q(5, 4)**6 > Q(26, 7) and Q(10, 9)**6 < 2
    assert pressure(Q("0.97")) > Q(7, 16) + 12 * Q("0.97") / 10
    n1, l1 = verify(Q("0.97"), Q("0.99"))
    n2, l2 = verify(Q("0.99"), Q("1.001"))
    assert (n1 + n2, l1 + l2) == (3030, 1535)

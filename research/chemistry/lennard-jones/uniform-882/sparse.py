# Adapted from Xinglang Zhang and Zhiqing Cui, pc-90225-contact, Apache-2.0.
# Source commit 092b156f2ac7e49d48ef57785c4a7576e072077b.
# Changes by bigdog69-lab with Codex, 26 December 2026.
# Changed the threshold and increased each of the six masses by 3%.

"""Exact cap and exterior test when at least one competitor has no triple."""

from math import comb
from flint import fmpq as Q, fmpq_mpoly_ctx

R = fmpq_mpoly_ctx.get(["r", "u"])
r, u = R.gens()
q = Q(441, 500) ** 6
a = Q(81, 100)
tau = Q(9, 64)
ell = Q(1, 8)
mu = Q(23, 20) * q
layers = [
    (Q(h, 100), Q(m, 1000) * Q(103, 100))
    for h, m in [(85, 330), (100, 128), (120, 110), (140, 74), (160, 74), (180, 5)]
]


def polynomial(lo, hi, weights):
    mid = (lo + hi) / 2
    xi0 = -r * r / 2 if mid < 2 else -r
    xi = xi0 + (r - xi0) * u
    y = r * r + 2 * tau * xi + tau * tau
    v = r + a
    # r*v^4 times the supply
    supply = (
        sum(
            (mass / (4 * h)) * (a * a - (r - h) ** 2)
            for h, mass in weights
            if abs(mid - h) < a
        )
        * v**4
    )
    if mid + a > 2:

        def scaled_I(x):
            return (r * r - a * a) / 4 - 2 * r * x / 3 + x**2 / 2

        supply += 3 * mu / (4 * a**3) * (scaled_I(v) - scaled_I(Q(2)) * v**4 / 16)
    need = r**14 * (1 - q * y**3) + y**6 * (
        2 * (q * r**8 - r**2) + ell * xi * (12 - 6 * q * r**6)
    )
    return supply * r**13 * y**6 - need * v**4


def transform(deg, lo, hi):
    # coefficients of (lo+hi*t)^i (1+t)^(deg-i)
    return [
        [
            sum(
                comb(i, h) * comb(deg - i, j - h) * lo ** (i - h) * hi**h
                for h in range(max(0, j + i - deg), min(j, i) + 1)
            )
            for j in range(deg + 1)
        ]
        for i in range(deg + 1)
    ]


def positive(poly, lo, hi):
    n, m = poly.degrees()
    b = transform(n, lo, hi)
    c = transform(m, Q(0), Q(1))
    grid = [[Q(0) for _ in range(n + 1)] for j in range(m + 1)]
    for (i, j), w in poly.terms():
        for l in range(n + 1):
            grid[j][l] += b[i][l] * w
    return all(
        sum(c[j][k] * grid[j][l] for j in range(m + 1)) > 0
        for l in range(n + 1)
        for k in range(m + 1)
    )


def check(weights, step):
    cost = 2 * (sum(w for h, w in weights) + mu / (8 * a**3))
    bound = 1 - q + q**2 / 2 + ell * (12 - 6 * q)
    if cost >= bound:
        raise ValueError("over budget")
    cuts = {Q(1), Q(2), 2 + a, 2 - a}
    cuts.update(h + a for h, _ in weights)
    cuts.update(x for x in (h - a for h, _ in weights) if x > 1)
    cuts = sorted(cuts)
    num = 0
    for lo, hi in zip(cuts, cuts[1:]):
        if hi > 2 + a:
            break
        poly = polynomial(lo, hi, weights)
        for i in range(step):
            s = lo + i * (hi - lo) / step
            t = s + (hi - lo) / step
            if not positive(poly, s, t):
                raise ValueError(("unresolved", s, t))
            num += 1
    return num, bound - cost


if __name__ == "__main__":
    num, gap = check(layers, 2)
    print("Sparse branch:", num, "positive rectangles; exact budget slack", gap)
    for bad in [layers[1:], layers * 2]:
        try:
            check(bad, 2)
        except ValueError as ex:
            print("Control rejected:", ex)
        else:
            raise RuntimeError("invalid control certified")


"""Compare the replay program at fixed points to direct high precision sums.

This optional diagnostic does not participate in the rigorous verification.
It reads the heights and charges without using any of the packet generator.
"""

import json
import sys
from functools import lru_cache
from pathlib import Path

import mpmath as m

m.mp.dps = 42
mp = m.mpf
B = json.loads(Path(sys.argv[1]).read_text())
Q = 2**39
T = mp(B["denominator"])
H = [mp(t) / 8 for t in B["heights"]]
k = B["k"] / T
beta = B["beta"] / T
half = mp(1) / 2


def score(s):
    return 4 * (s**-3 - s**-6)


def c(s):
    return s**-4 - 2 * s**-7


def ip(arr, v):
    for a, x in enumerate(H):
        if v <= x:
            if v == x:
                return arr[a] / T
            return ((v - H[a - 1]) * arr[a] + (x - v) * arr[a - 1]) / (
                (x - H[a - 1]) * T
            )
    return arr[-1] / T


@lru_cache(None)
def weights(v):
    sph = []
    plane = []
    for g in B["spherical"]:
        f = mp(g["frequency"])
        for row in g["rows"]:
            w = [ip(x, v) for x in zip(*row["values"])]
            h = [x / T for x in row["anchor"]]
            sph.append((f, w, h))
    for g in B["polar"]:
        f = mp(g["frequency"])
        r = mp(g["fraction"])
        a = f * m.sqrt(1 - r * r)
        b = f * r
        for row in g["rows"]:
            x, y = [ip(x, v) for x in zip(*row["values"])]
            plane.append((a, b, mp(g["decay"]), x + 1j * y, row["anchor"][0] / T))
    return ip(B["a"], v), ip(B["u"], v), sph, plane


@lru_cache(maxsize=100000)
def j0(a, t):
    return m.besselj(0, a * m.sqrt(t))


@lru_cache(maxsize=100000)
def sinc(f, t):
    return m.sinc(f * m.sqrt(t))


def direct(v, w, e, z):
    x, b, sp, pl = weights(v)
    y, h, sp1, pl1 = weights(w)
    d = v - e * w
    s = max(mp(1), (d if e else d - half) ** 2) + z
    rho = s - (d if e else d - half) ** 2
    assert rho >= 0
    if e:
        r = c(s) * (k * rho + d * (x - e * y)) + beta * score(s) - b - h
    else:
        l = s + 2 * v
        r = c(s) * ((v - half) * (x - half) + k * rho) + c(l) * (
            (v + half) * (x + half) + k * rho
        )
        r += beta * (score(s) + score(l) - mp("47.84") / 12) + 11 * b - mp(1) / 12
    for (f, u, anchor), (_, a, _) in zip(sp, sp1):
        if e:
            for i in range(3):
                for j in range(3):
                    r += (
                        u[i]
                        * a[j]
                        * sinc(
                            f,
                            rho + (v + (i - 1) * half - e * (w + (j - 1) * half)) ** 2,
                        )
                    )
        else:
            for i in range(3):
                for j in range(3):
                    r += u[i] * u[j] * sinc(f, ((i - j) * half) ** 2) / 2
            for i in range(-2, 3):
                xi = anchor[abs(i)] * (2 if i == 0 else 1)
                for j in range(3):
                    r += xi * u[j] * sinc(f, rho + (v + (j - 1) * half - i * half) ** 2)
                for j in range(-2, 3):
                    xj = anchor[abs(j)] * (2 if j == 0 else 1)
                    r += xi * xj * sinc(f, ((i - j) * half) ** 2) / 24
    for (a, omega, g, p, anchor), (_, _, _, p1, _) in zip(pl, pl1):
        p *= m.exp(1j * omega * v)
        p1 *= m.exp(1j * omega * w)
        other = anchor if not e else (m.conj(p1) if e == 1 else p1)
        val = m.re(p * other) * j0(a, rho) * m.exp(-g * (rho + d * d))
        r += val
        if not e:
            r += abs(p) ** 2 / 2 + anchor**2 / 24
    return r


def audit():
    mx = mp(0)
    rows = 0
    for line in Path(sys.argv[2]).read_text().splitlines():
        i, e, p, q, l, r, u, z, t, lo, hi = map(int, line.split())
        d = mp(l) / 8 + mp((r - l) * u) / 64
        if e:
            a = H[p]
            b = H[p + 1] if p + 1 < len(H) else mp(18.5)
            x = H[q]
            y = H[q + 1] if q + 1 < len(H) else mp(18.5)
            L = max(a, min(d + e * x, d + e * y))
            U = min(b, max(d + e * x, d + e * y))
            assert L <= U
            v = L + (U - L) * t / 8
            w = e * (v - d)
        else:
            v = w = d
        s = direct(v, w, e, mp(z) / 16)
        assert i == rows // 5
        # Site constants were rounded up to form an upper bound.
        assert lo <= s * 64 * Q + (64 * 512 if e == 0 else 0) and s * 64 * Q <= hi, (
            i,
            line,
            s,
            lo / (64 * Q),
            hi / (64 * Q),
        )
        mx = max(mx, abs(s - mp(lo + hi) / (128 * Q)))
        rows += 1
    assert rows and rows % 5 == 0
    print("Direct formula checks:", rows)
    print("Maximum discrepancy from interval midpoint:", m.nstr(mx, 5))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    audit()

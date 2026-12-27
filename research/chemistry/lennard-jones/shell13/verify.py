"""Recompute the integer inequalities in Shell13.lean with standard Python.

This audit rebuilds coefficients from the weights. It checks the two tail
estimates, the comparison, each leaf and coverage by the binary trees.
Lean additionally proves all the analytic lemmas, gluing and statement.
Adapted from the single-frequency certificate by @sturdy4days. See NOTICE.
"""

import itertools
import math
import re
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# Parameters and rows, in millionths. The first column is used twice.
a, k, beta, u0, u1, ray = (313641, 52376, 60714, 12190, 3105, 60320)
weights = {
    "L": [[9106, -241356, 126331, -143413, 125745, -179099, 47820, -24078]],
    "H": [
        [47360, 20605, -70092, 16806, -15060, 39161, 11429, 37517],
        [-53856, 497185, 69439, -107882, 83896, -64947, 626720, -116474],
    ],
}
colors = ("L", "H")
freq = {"L": 30, "H": 39}
figures = (0, 1, 2, 3, 4, 6, 7, 9)
args = {
    0: "1 d s d 0 0",
    1: "1 d s (3/2) (3/2-d) (3/2*(3/2-d))",
    2: "1 d s (3/2) (3/2) (3/2*(3/2))",
    3: "1 d s (3/2) 0 0",
    4: "1 d s ((d+3/2)/2) ((3/2-d)/2) (d*(3/2-d)/2)",
    6: "(-1) d s (3/2) (d-3/2) (3/2*(d-3/2))",
    7: "(-1) d s (d/2) (d/2) (d/2*(d/2))",
    9: "(-1) d s (3/2) (3/2) (3/2*(3/2))",
}


def knot(Q, n, r, M, i):
    val = 2
    x = r * r * i
    y = 100 * M
    for m in range(n):
        val = (
            val * y * y * (4 * m + 2) * (4 * m + 3) * (4 * m + 4) * (4 * m + 5)
            + x ** (2 * m + 2)
            - x ** (2 * m + 1) * y * (4 * m + 4) * (4 * m + 5)
        )
        assert val >= 0
    return Q * val // (y ** (2 * n) * math.factorial(4 * n + 1))


def exact(x):
    assert int(x) == x, x
    return int(x)


def fit(f):
    a, b, c = f(0), f(1), f(2)
    w = F(c - 2 * b + a, 2)
    return [exact(y) for y in [a, b - a - w, w]]


def mul(v, c):
    return [exact(x * c) for x in v]


def plus(*v):
    return [sum(z) for z in zip(*v)]


def blocks(c):
    q = weights[c]
    return [
        tuple(tuple(row[j] for row in q) for j in J)
        for J in [[0, 1, 0], [2, 3, 4], [5, 6, 7]]
    ]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def wave_data(c):
    p, q, B = blocks(c)
    W = B + B
    o = [-1, 0, 1]
    z = [0, 1, 2, 0, -1, -2]

    def group(U, V, Y, Z, cnt):
        return [
            sum(
                dot(Y[i], Z[j])
                for i, x in enumerate(U)
                for j, y in enumerate(V)
                if x - y == k
            )
            for k in range(-cnt, cnt + 1)
        ]

    def fold(g):
        return [
            sum(g[j] for j in range(len(g)) if abs(j - len(g) // 2) == k)
            for k in range(len(g) // 2 + 1)
        ]

    h = mul(fold(group(z, z, W, W, 4)), F(1, 2))
    d0 = group(o, z, p, W, 3)
    d1 = group(o, z, q, W, 3)
    diag = [
        fold(group(o, o, p, p, 2)),
        fold(plus(group(o, o, q, p, 2), group(o, o, p, q, 2))),
        fold(group(o, o, q, q, 2)),
    ]
    chart = {
        sg: list(
            zip(
                *[
                    group(o, [sg * i for i in o], A, D, 2)
                    for A, D in [(p, p), (q, p), (p, q), (q, q)]
                ]
            )
        )
        for sg in [1, -1]
    }
    wave = [knot(10**15, 11, freq[c], 4, i * i) - 10**15 for i in range(5)]

    def up(g, den):
        return math.ceil(
            F(
                sum(
                    x * (y + (0 if i == 0 else (1 if x > 0 else -1)))
                    for i, (x, y) in enumerate(zip(g, wave))
                ),
                den * 10**15,
            )
        )

    H = up(h, 1)
    P = [up(g, 2) for g in diag]
    return {
        "p": p,
        "q": q,
        "B": B,
        "chart": chart,
        "h": h,
        "d0": d0,
        "d1": d1,
        "diag": diag,
        "wave": wave,
        "H": H,
        "P": P,
    }


data = {c: wave_data(c) for c in colors}
diag = plus(*[d["P"] for d in data.values()])
H = sum(d["H"] for d in data.values())
qsite = plus(
    diag,
    [
        10 * u0 * 10**6 + math.ceil(F(H - beta * 4432 * 10**4 - 10**12, 11)),
        10 * u1 * 10**6,
        0,
    ],
)


def pp(v, d):
    return v[0] + d * v[1] + d * d * v[2]


def site(hi):
    T = F(3, 2)

    def g(d):
        return T if hi else d

    def half(d, h):
        return 4 * 10**6 * ((d + h) * (h * 10**6 + a * g(d)) - k * (d + h) ** 2)

    row = [
        fit(lambda d: 4 * pp(qsite, g(d))),
        fit(lambda d: half(d, F(-1, 2))),
        fit(lambda d: half(d, F(1, 2))),
    ]
    for c in colors:
        dt = data[c]
        for x, y in zip(dt["d0"], dt["d1"]):
            row.append(fit(lambda d, x=x, y=y: 4 * (x + g(d) * y)))
    return row


def pair(i):
    R = F(3, 2)

    def lerp(d):
        d = F(d)
        return {
            0: (d, 0, 0),
            1: (R, R - d, R * (R - d)),
            2: (R, R, R * R),
            3: (R, 0, 0),
            4: ((d + R) / 2, (R - d) / 2, d * (R - d) / 2),
            6: (R, d - R, R * (d - R)),
            7: (d / 2, d / 2, d * d / 4),
            9: (R, R, R**2),
        }[i]

    sign = 1 if i <= 4 else -1
    row = [
        fit(lambda d: 4 * 10**6 * (-2 * u0 - u1 * sum(lerp(d)[:2]))),
        fit(
            lambda d: 4 * 10**6 * (d * a * (lerp(d)[0] - sign * lerp(d)[1]) - k * d * d)
        ),
    ]
    for c in colors:
        for A, B, C, D in data[c]["chart"][sign]:
            row.append(
                fit(
                    lambda d, A=A, B=B, C=C, D=D: (
                        4 * (A + B * lerp(d)[0] + C * lerp(d)[1] + D * lerp(d)[2])
                    )
                )
            )
    return row


R = 4096
R2 = R * R
R4 = R2 * R2
T = 4 * R2
Q = 10**7
norm = 512 * R4


def arcs(i, hi):
    static = lambda x: [4 * x * 10**6, 0, 0]
    F = [0, 0, 0]
    if i < 10:
        row = pair(i)
        s = [0, 0, 4] if hi else [4, 0, 0]
        t = [
            (row[0], "F", F),
            (row[1], "C", s),
            (static(k), "h", s),
            (static(beta), "S", s),
        ]
        for l, c in enumerate(colors):
            for dx in range(-2, 3):
                t.append((row[2 + 5 * l + dx + 2], c, [s[0] + dx**2, 4 * dx, s[2]]))
    else:
        row = site(hi)
        u, v = ([1, -4, 4], [1, 4, 4]) if hi else ([4, 0, 0], [4, 8, 0])
        t = [
            (row[0], "F", F),
            (row[1], "C", u),
            (row[2], "C", v),
            (static(k), "h", u),
            (static(k), "h", v),
            (static(beta), "S", u),
            (static(beta), "S", v),
        ]
        for l, c in enumerate(colors):
            for dx in range(-3, 4):
                t.append(
                    (
                        row[3 + 7 * l + dx + 3],
                        c,
                        [u[0] - 1 + dx**2, u[1] + 4 * (dx + 1), u[2]],
                    )
                )
    return tuple((tuple(p), f, tuple(g)) for p, f, g in t)


def inv(j, c, n):
    return Q * c * T**n // j**n


def sharp(j, A, B, n):
    u = inv(j, A, n)
    return max(u + 1, inv(j, B, n + 3) + 1 - u)


@lru_cache(None)
def sv(f, j):
    if f == "F":
        return Q
    if f == "C":
        return inv(j, 1, 4) - inv(j, 2, 7)
    if f == "h":
        return inv(j, 1, 3) - inv(j, 2, 6)
    if f == "S":
        return inv(j, 4, 3) - inv(j, 4, 6)
    n = ([8, 14, 20, 36] if f == "L" else [10, 17, 26, 47])[
        sum(j > v * T for v in (8, 32, 80))
    ]
    return knot(Q, n, freq[f], T, j) - Q


@lru_cache(None)
def cur(f, j):
    if f == "F":
        return Q, 0, 0
    if f == "C":
        return 1 + inv(j, 1, 4), sharp(j, 4, 14, 5), sharp(j, 20, 112, 6)
    if f == "h":
        return 1 + inv(j, 1, 3), sharp(j, 3, 12, 4), sharp(j, 12, 84, 5)
    if f == "S":
        return 1 + inv(j, 4, 3), sharp(j, 12, 24, 4), sharp(j, 48, 168, 5)
    r = freq[f]
    n = 140000
    for _ in range(8):
        n = (n + (j // n if n else 0)) // 2
    b = r * n if n * n <= j else 0

    def capped(c, N, D):
        return c if not b else min(c, 1 + Q * N // D)

    u = 81920
    return (
        capped(Q, u, b),
        capped((Q * r**2 + 599) // 600, r * r * u * u * (b + u), 200 * b**3),
        capped(
            (Q * r**4 + 599999) // 600000,
            r**4 * u**3 * (b * b + 3 * u * u),
            40000 * b**5,
        ),
    )


def at(p, x):
    return p[0] * R2 + x * (p[1] * R + p[2] * x)


def lip(p, l, r):
    return max(abs(p[1] * R + 2 * p[2] * l), abs(p[1] * R + 2 * p[2] * r))


@lru_cache(None)
def coordang(A, x, y):
    res = 0
    for p, f, g in A:
        j = at(g, x) + 4 * y
        assert (0 if f in ["L", "H", "F"] else T) <= j <= 280 * T, (x, y, f, g, j)
        res += at(p, x) * sv(f, j) + at(tuple(abs(v) for v in p), x)
    return res * norm


def err(A, l, r, b, t):
    X = Y = 0
    for p, f, g in A:
        assert not g[2] or g[2] > 0 and g[1] * R + 2 * g[2] * l >= 0
        j = min(at(g, l), at(g, r)) + 4 * b
        m, h, c = cur(f, j)
        d = lip(g, l, r)
        w = 4 * max(abs(at(p, l)), abs(at(p, r))) + abs(p[2]) * (r - l) ** 2
        X += (
            128 * R4 * abs(p[2]) * m
            + 32 * R2 * lip(p, l, r) * h * d
            + w * (c * d * d + 8 * R2 * h * abs(g[2]))
        )
        Y += c * w
    return X * (r - l) ** 2, 16 * Y * (t - b) ** 2


@dataclass
class Node:
    box: tuple
    axis: int = 0
    child: tuple = ()
    code: int = 0
    depth: int = 0
    size: int = 1


def branch(A, l, r, b, t):
    N = Node((l, r, b, t))
    x, y = err(A, l, r, b, t)
    v = max(coordang(A, u, w) for u in (l, r) for w in (b, t))
    if x + y + v < 0:
        return N
    assert v < 0, (l, r, b, t, v / (norm * R2 * Q * 4e12))
    assert (r - l > 1 and x > 0) or (t - b > 1 and y > 0), (l, r, b, t, x, y, v)
    if y <= x and r - l > 1 or t - b <= 1:
        m = (l + r) // 2
        L = branch(A, l, m, b, t)
        H = branch(A, m, r, b, t)
    else:
        N.axis = 1
        m = (b + t) // 2
        L = branch(A, l, r, b, m)
        H = branch(A, l, r, m, t)
    N.child = L, H
    bits = max(1, L.code.bit_length())
    if bits >= 65536:
        raise ValueError("large tree")
    N.code = (((H.code << bits) + L.code) * 65536 + bits) * 2 + N.axis
    N.depth = 1 + max(L.depth, H.depth)
    N.size = L.size + H.size
    return N


def pieces():
    for i in figures:
        if i in [0, 1, 2, 4, 7]:
            yield i, False, 0, R
        l, r = {
            0: (1, 1.5),
            1: (1, 1.5),
            2: (1, 10),
            3: (1.5, 10),
            4: (1, 1.5),
            6: (1.5, 3),
            7: (1, 3),
            9: (3, 10),
        }[i]
        yield i, True, int(l * R), int(r * R)
    yield 10, False, 0, 6144
    yield 11, True, 6144, 40960


def audit_trial(lean):
    # Translated centre and twelve vertices.
    pts = [(9203, 9203, 9203)]
    for i in range(3):
        for v, w in itertools.product([-1, 1], repeat=2):
            x = (0, 5688 * v, 9203 * w)
            pts.append(tuple(y + 9203 for y in (x[-i:] + x[:-i])))
    for coord in zip(*pts):
        assert "![" + ",".join(map(str, coord)) + "]" in lean
    ds = [
        sum((a - b) ** 2 for a, b in zip(x, y))
        for x, y in itertools.combinations(pts, 2)
    ]
    assert len(ds) == 78 and min(ds) >= 10**8
    score = sum((4 * 10**30 * (d**3 - 10**24)) // d**6 for d in ds)
    assert score == 44326752 and score >= 44320000
    print("Trial, integer score:", score)


def analytic_checks():
    # Interpolation and the large-argument bounds used in the proof.
    A, K, C, B = [F(x, 10**6) for x in (a, k, beta, ray)]
    assert 0 <= K < A <= F(1, 3) and F(1, 2) - F(3, 2) * A <= B
    assert (1 - A) ** 2 <= 16 * (A - K) * (K + B)
    assert 11 * B + C * F(4432, 800) <= 1
    for x, y in itertools.product([F(0), F(3, 2)], repeat=2):
        cost = 0
        for color, den in zip(colors, [27, 35]):
            P, Q0, _ = blocks(color)
            for i, j in itertools.product(range(3), repeat=2):
                cost += F(
                    abs(
                        dot(P[i], P[j])
                        + x * dot(Q0[i], P[j])
                        + y * dot(P[i], Q0[j])
                        + x * y * dot(Q0[i], Q0[j])
                    ),
                    den * 10**12,
                )
        assert cost + F(1, 2000) <= (2 * u0 + u1 * (x + y)) / 10**6
    for x in [F(0), F(3, 2)]:
        cost = F(pp(qsite, x), 10**12)
        for color, den in zip(colors, [25, 32]):
            d = data[color]
            cost += sum(
                F(abs(a + b * x), den * 10**12) for a, b in zip(d["d0"], d["d1"])
            )
        assert cost <= -F(1, 1000)
    assert qsite[2] >= 0
    print("Interpolation and tail constants passed.")


def encode(node, limit, leaves):
    if node.size > limit:
        for child in node.child:
            encode(child, limit, leaves)
    else:
        leaves.append((node.box, node.depth, node.code))


def replay(lean):
    total = pieces_seen = 0
    names = []
    for i, hi, l, r in pieces():
        A = arcs(i, hi)
        key = "grid" + str(i) + ("b" if hi else "a")
        stem = "pairArcs " + str(i) if i < 10 else "siteArcs"
        stem += " " + str(hi).lower()
        tree = branch(A, l, r, 0, 2**31)
        leaves = []
        encode(tree, 100, leaves)
        total += tree.size
        for idx, (box, depth, code) in enumerate(leaves, 1):
            name = f"{key}_{idx}"
            assert (
                f"theorem {name} : Box ({stem}) "
                + " ".join(map(str, box))
                + f" :=\n  tile {depth} {hex(code)}\n"
                in lean
            )
            names.append(name)
        pieces_seen += 1
        print(
            key,
            tree.size,
            "rectangles,",
            len(leaves),
            "group" if len(leaves) == 1 else "groups",
        )
    assert (
        len(names) == len(re.findall(r"theorem grid[0-9]+[ab]_[0-9]+ :", lean)) == 113
    )
    assert pieces_seen == 15 and total == 3172
    print(total, "leaf rectangles passed. All subdivision codes matched.")


if __name__ == "__main__":
    lean = Path(__file__).with_name("Shell13.lean").read_text(encoding="utf8")
    audit_trial(lean)
    analytic_checks()
    replay(lean)

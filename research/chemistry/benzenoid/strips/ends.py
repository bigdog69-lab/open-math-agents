"""Cap identities. Use Python 3.10+, SymPy and python-flint.
z denotes a formal unit phase. Its inverse is its conjugate.
"""

from pathlib import Path
from runpy import run_path
from itertools import product
from sympy import I, Matrix, expand, symbols

if not __debug__:
    raise RuntimeError("Assertions are required")
lib = run_path(str(Path(__file__).with_name("entries.py")))
state = lib["state"]
T = lib["T"]
rev = lib["lib"]["rev"]
u, p, d, c, b, r, z = symbols("u p d c b r z")
q = u + d
v = 1 - u * b


def full(z):
    # Sum of cosines is written z + 1/z even on the neutral coordinates.
    P = p * q - c * c
    a = [
        u * P + p + q + c * (z + 1 / z),
        u * p + 1,
        P,
        p,
        r**2 * (u * q + 1),
        u * r * r,
        q * r * r,
        r * r,
    ]
    for i in range(4):
        a[i + 4] += b * a[i]
    for f in (z, 1 / z):
        a.extend(
            [
                r * (q + c * f),
                r,
                p + c * f,
                r * r + b * (p + c * f),
                r * (1 - u * c * f),
                r * c * f,
            ]
        )
    return a


def block(z):
    return Matrix([[p, I, -c / z], [I, u, I], [-c * z, I, q]])


def minor(H, A, B):
    rows = sorted({0, 1, 2} - A)
    cols = sorted({0, 1, 2} - B)
    return (
        (-1) ** (sum(A) + sum(B))
        * (-r) ** (int(0 in A) + int(0 in B))
        * H.extract(rows, cols).det()
    )


def port(H, A, B):
    m = minor(H, A, B)
    if 0 in A and 0 in B:
        m += b * minor(H, A - {0}, B - {0})
    return m


def pre(z):
    n0 = b * p + r * r
    n1 = v * p - u * r * r
    a = [n0, n1, b, v, d * n0 - b * c * c, d * n1 - v * c * c, b * d, v * d]
    for f in (z, 1 / z):
        a.extend([b * c * f, v * c * f, r, d * r, c * r * f, 0])
    return a


a = full(z)
y = pre(z)
H = block(z)
for i in range(20):
    A, B, h = state(i)
    assert expand(I**h * port(H, A, B) - a[i]) == 0
    for transpose in [False, True]:
        K = H.T if transpose else H
        left = {2 - t for t in B}
        right = {2 - t for t in A}
        assert (
            expand(I ** (-h) * port(K, left, right) - full(1 / z if transpose else z)[rev(i)])
            == 0
        )
    val = sum(y[j] * int(co) * u**k for j in range(20) for k, co in enumerate(T[i][j]) if co)
    assert expand(val - a[i]) == 0
print("PASS 20 left cap entries, 40 right cap entries, 20 early identities.")
# Check scalar identities from the endpoint estimates.
x, t = symbols("x t")
g = (8 + 22 * x) * (x * x - x + 1) - 7 * (1 + x) * (x * x + 1)
assert expand(g - (1 + x * (15 * x * x - 21 * x + 7))) == 0

assert expand(20 * (15 * x * x - 21 * x + 7) - 3 * (10 * x - 7) ** 2 + 7) == 0

A, B = symbols("A B")
assert (
    expand(
        (A - A * A - t * t) * (B - B * B - t * t)
        - t * t * (A - B) ** 2
        - (A * (1 - B) - t * t) * (B * (1 - A) - t * t)
    )
    == 0
)
print("PASS scalar polynomial identities.")

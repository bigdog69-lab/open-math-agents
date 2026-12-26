# Adapted from Xinglang Zhang and Zhiqing Cui, pc-90225-contact, Apache-2.0.
# Source commit 092b156f2ac7e49d48ef57785c4a7576e072077b.
# Changes by bigdog69-lab with Codex, 26 December 2026.
# Added the transverse second variation, changed threshold and table resolution.

"""Prepare the rational majorant and rigorous tables for the integer checker."""

from flint import arb, ctx
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

ctx.prec = 144
U, P, N, D = 2**20, 2**36, 4096, 8192
Q = F(441, 500) ** 6
R = F(5, 2)
terms = [(1, arb(1) / 2), (1, arb(1) / 6), (-2, arb(1) / 12)]
mass = sum(w * 16 * v * v * v.sqrt() / 15 for w, v in terms)


def number(x):
    return arb(x.numerator) / x.denominator


def data(path):
    head, *rows = [
        tuple(map(int, line.split())) for line in path.read_text().splitlines()
    ]
    d, r, mult, trans = head
    if (
        (d, r) != (8820, 25000)
        or not 17 * P // 128 <= mult <= 19 * P // 128
        or not 0 <= 1000 * trans <= 3 * P
        or not 0 < len(rows) <= 384
    ):
        raise ValueError("parameters")

    def f(x):
        return max(0, 1 - 2 * x, min(1, F(4, 3) - 4 * x))

    price = F(0)
    for h, a, w in rows:
        if not 0 <= a <= 4 * U or not 0 <= h <= 4 * U or not 0 < w <= P:
            raise ValueError("ring")
        price += F(w, P) * (
            1 - sum(f(F(h * h + (a - o) ** 2, U**2)) for o in [U // 2, -U // 2])
        )
    L = F(mult, P)
    J, tau, cutoff = F(trans, P), F(9, 64), F(13, 4)
    if not (
        P*Q // 1 == 32351271522 and Q < F(12, 25)
        and 1 - 6*L - 18*J > 0 and 2 - (1-tau)**-3 - 18*J > 0
        and abs(L-tau)+tau**2*(1-tau/cutoff)**-8/(2*cutoff)+J/cutoff < F(1, 64)
    ):
        raise ArithmeticError("analytic coefficients")
    slack = (
        number(1 - Q + 3 * Q * Q / 4 + (L + 2 * F(trans, P)) * (12 - 6 * Q) - price)
        - number(4 * Q / (3 * R**3) + 6 * F(1, 64) * Q / R**4) / mass
    )
    if not slack > 0:
        raise ValueError("budget")
    print("rings", len(rows), "budget slack", slack, flush=True)
    return mult, trans, rows


def tables(mult, trans, rows):
    yield f"{mult} {trans} {len(rows)}"
    for h, a, w in rows:
        yield f"{h} {a} {w}"
    for j in range(N + 1):
        y = arb.pi() * j / N
        s = y.sin() * P / arb.pi()
        n = 0 if j in (0, N) else int(s.floor().unique_fmpz())
        if j not in (0, N) and not n < s < n + 1:
            raise ArithmeticError("sine")
        yield str(n)
    for j in range(D, 4 * D + 1):
        c = arb(5) / 2 - arb(j) / D
        A = B = arb(0)
        for w, v in terms:
            z = c.max(-v.sqrt()).min(v.sqrt())
            A += w * (
                8 * v * v * v.sqrt() / 15 - (v * v * z - 2 * v * z**3 / 3 + z**5 / 5)
            )
            B += w * (v - z * z) ** 3 / 6
        if not A > arb(1) / P:
            yield "0 0"
        else:
            lower = max(0, int((P * A / mass).lower().floor().unique_fmpz()) - 1)
            upper = max(0, int((P * B / A).upper().ceil().unique_fmpz()) + 1)
            if not (lower < P * A / mass and upper > P * B / A):
                raise ArithmeticError("tail")
            yield f"{lower} {upper}"


def compile_checker(directory):
    binary = Path(directory) / "cover"
    source = Path(__file__).with_name("cover.cpp")
    subprocess.run(
        [
            "g++",
            "-std=c++17",
            "-O3",
            "-fsanitize=signed-integer-overflow",
            "-fno-sanitize-recover=all",
            "-Wall",
            "-Wextra",
            str(source),
            "-o",
            str(binary),
        ],
        check=True,
    )
    return binary


def check(binary, values):
    payload = "\n".join(tables(*values)) + "\n"
    subprocess.run([str(binary)], text=True, input=payload, check=True)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        sys.exit("usage: verify.py [rings.txt]")
    path = (
        Path(sys.argv[1])
        if len(sys.argv) == 2
        else Path(__file__).with_name("rings.txt")
    )
    try:
        values = data(path)
        with TemporaryDirectory() as directory:
            check(compile_checker(directory), values)
    except (
        ValueError,
        ArithmeticError,
        RuntimeError,
        OSError,
        subprocess.CalledProcessError,
    ) as err:
        sys.exit("not certified: " + str(err))
    print("Both the strict cost test and the meridian cover passed.")


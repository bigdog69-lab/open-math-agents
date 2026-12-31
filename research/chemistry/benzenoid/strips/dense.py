"""Numerical cross-check, independent of the polynomial proof.
Build both end matrices and the tangle of wires, then compare a dense
determinant to the transfer at general phases. Uses NumPy, python-flint and SymPy.
"""

from pathlib import Path
from runpy import run_path
import numpy as np
from sympy import lambdify

if not __debug__:
    raise RuntimeError("Assertions are required")
lib = run_path(str(Path(__file__).with_name("ends.py")))
f = lambdify([lib[n] for n in ("u", "p", "d", "c", "b", "r", "z")], lib["a"], "numpy")
T = lib["T"]
S = [lib["rev"](j) for j in range(20)]
Q, R = (np.array(lib["lib"][k]) for k in ["Q", "R"])
rng = np.random.default_rng(1879)


def sample(u):
    A = rng.normal(size=(2, 2))
    V = np.linalg.inv(np.eye(2) + A @ A.T) / u
    a, b = rng.random(2)
    g = rng.random() * np.sqrt(min(a * (1 - b), b * (1 - a)))
    return (
        u + V[0, 0] + a / u,
        V[1, 1],
        abs(V[1, 0]),
        b / u,
        g / u,
        np.exp(2j * np.pi * rng.random()),
    )


def dense(u, left, right, angles):
    n = len(angles)
    H = u * np.eye(3 * (n + 2), dtype=complex)

    def link(i, j, amplitude):
        H[i, j] = 1j * amplitude
        H[j, i] = 1j * amplitude.conjugate()

    for j, a in enumerate(angles):
        h = 3 * (j + 1)
        link(h, h + 1, a)
        if j:
            for i in range(3):
                link(h - 3 + i, h + 2 - i, 1.0)
    for h, m, (p, d, c, b, r, z) in [(0, 3, left), (3 * (n + 1), 3 * n, right)]:
        H[h, h] = p
        H[h + 2, h + 2] += d
        H[h, h + 2] = -c / z
        H[h + 2, h] = -c * z
        H[m, m] += b
        link(h, h + 1, 1.0)
        link(h + 1, h + 2, 1.0)
        for i, g in enumerate([-r, 1.0, 1.0]):
            link(h + i, m + i, g)
    return np.linalg.det(H)


def transfer(u, left, right, angles):
    x = np.array(f(u, *left))
    y = np.array(f(u, *right))
    t = np.array(
        [[sum(int(a) * u**k for k, a in enumerate(entry)) for entry in row] for row in T]
    )
    for i, alpha in enumerate(angles):
        a = alpha.conjugate() if i % 2 == 0 else alpha
        x = a**R * (t @ (a ** (-Q) * x))
    if len(angles) % 2 == 1:
        y = y.conj()
    return x @ y[S]


def main():
    count = 0
    worst = 0.0
    for n in [2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 17, 20, 25, 32, 45]:
        for k in range(28):
            u = 10 ** rng.uniform(-1.5, 1.0)
            left, right = sample(u), sample(u)
            angles = np.exp(2j * np.pi * rng.random(n))
            direct = dense(u, left, right, angles)
            value = transfer(u, left, right, angles)
            rel = abs(value - direct) / abs(direct)
            if rel > 2e-8:
                raise ArithmeticError((n, k, direct, value, rel))
            maximum = dense(u, left[:-1] + (1.0,), right[:-1] + (1.0,), np.ones(n))
            assert abs(direct) <= (1 + 2.0e-8) * abs(maximum)
            count += 1
            worst = max(rel, worst)
    print("PASS", count, "dense determinants at arbitrary phases, relative errors below 2e-8.")


if __name__ == "__main__":
    main()

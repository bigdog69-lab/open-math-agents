"""Independent numerical checks by dense determinants, for orientation errors only.
The mathematical sign tests use integer polynomials, never floating point here.
"""

import numpy as np
from itertools import product

Q = np.array([0] * 8 + [1, 1, 0, 0, 1, 1] + [-1, -1, 0, 0, -1, -1])
R = np.array([0] * 8 + [0, 0, 1, 1, 1, 1] + [0, 0, -1, -1, -1, -1])
S = np.array([0, 4, 2, 6, 1, 5, 3, 7, 10, 11, 8, 9, 12, 13, 16, 17, 14, 15, 18, 19])
bar = np.array([*range(8), *range(14, 20), *range(8, 14)])
J = S[bar]
D = np.array([0] * 4 + [2] * 4 + [1, 1, 0, 2, 1, 1] * 2)


def local(u, w=None, v=None):
    w = u if w is None else w
    v = u if v is None else v
    F = lambda a: [[a, 1], [1, 0]]
    A, B, C = F(w), F(u), F(v)
    t = np.zeros((20, 20))
    for a, b, c, i, j, k in product((0, 1), repeat=6):
        t[4 * c + 2 * b + a, 4 * i + 2 * j + k] = A[a][i] * B[b][j] * C[c][k]
    for i, j in product((0, 1), repeat=2):
        t[4 * i, j] += C[i][j]
    for h in [0, 6]:
        k, e, z, W = 8 + h, 10 + h, 12 + h, 13 + h
        for i, j in product((0, 1), repeat=2):
            for r, s in [(4 * i, k + j), (e + i, j), (e + i, k + j)]:
                t[r, s] = C[i][j]
            t[k + i, e + j] = A[i][j]
        t[k, z] = t[z, e] = t[z, W] = t[W, z] = 1
        t[z, z] = -u
    return t


def dressed(t, a):
    return a ** R[:, None] * t * (a.conjugate() ** Q[None, :])


def cap(u, a, b, h, d, f, g, theta=1.0):
    p = u + (a + d) / u
    q = u + b / u
    R = h / u
    r = g / u
    B = f / u
    s = R * theta
    out = np.zeros(20, complex)
    out[:8] = [
        u * p * q + p + q - u * R**2 + 2 * s.real,
        u * p + 1,
        p * q - R**2,
        p,
        r * r * (u * q + 1),
        r * r * u,
        r * r * q,
        r * r,
    ]
    out[8:14] = [r * (q + s), r, p + s, r * r, r * (1 - u * s), r * s]
    out[4:8] += B * out[:4]
    out[11] += B * out[10]
    out[14:] = out[8:14].conj()
    return out


def sample(u, rng):
    A = rng.normal(size=(2, 2))
    V = np.linalg.inv(np.eye(2) + A @ A.T)
    a, b = rng.random(2)
    g = rng.random() * np.sqrt(min(a * (1 - b), b * (1 - a)))
    return V[0, 0], V[1, 1], abs(V[1, 0]), a, b, g, np.exp(2j * np.pi * rng.random())


def graph(u, left, right, phi, bends):
    n = len(phi)
    H = np.eye(3 * (n + 2), dtype=complex) * u

    def edge(i, j, g):
        H[i, j] = 1j * g
        H[j, i] = 1j * g.conjugate()

    # Consecutive straight columns have reversed labels.
    # In the bend two inactive rail vertices are omitted. The active rail
    # is joined by an effective negative imaginary edge.
    gone = []
    for j, a in enumerate(phi):
        h = 3 * (j + 1)
        edge(h, h + 1, a)
        if j:
            if j - 1 in bends:
                b, c, r = bends[j - 1]
                gone.extend([h - 1, h + 2])
                H[h - 3, h - 3] += b
                H[h, h] += c
                edge(h - 3, h, -r)
                edge(h - 2, h + 1, 1.0)
                edge(h - 6, h + 3, 1.0)
            else:
                for i in range(3):
                    edge(h - 3 + i, h + 2 - i, 1.0)
    for j, k, (a, b, h, d, f, g, z) in [(0, 3, left), (3 * (n + 1), 3 * n, right)]:
        H[j, j] += (a + d) / u
        H[j + 2, j + 2] += b / u
        H[j, j + 2] = -h / u / z
        H[j + 2, j] = -h / u * z
        H[k, k] += f / u
        edge(j, j + 1, 1.0)
        edge(j + 1, j + 2, 1.0)
        for i, v in enumerate([-g / u, 1.0, 1.0]):
            edge(j + i, k + i, v)
    alive = np.array(sorted(set(range(len(H))) - set(gone)))
    return np.linalg.det(H[np.ix_(alive, alive)])


def program(u, left, right, phi, bends):
    x = cap(u, *left)
    y = cap(u, *right)
    t = local(u)
    for j, a in enumerate(phi):
        U = t
        if j in bends:
            U = local(u, u + bends[j][0], 0.0)
        if j - 1 in bends:
            U = local(u, u + bends[j - 1][1], 0.0)
        x = dressed(U, a.conjugate() if j % 2 == 0 else a) @ x
        if j in bends:
            x = (bends[j][-1] ** D) * x[J]
    if len(phi) % 2:
        y = y.conj()
    return x @ y[S]


def many(n, rng):
    k = int(rng.integers(1, 5))
    v = {}
    while k < n - 2:
        a, b = rng.random(2)
        r = rng.random()
        v[k] = (a, b, r)
        k += int(rng.integers(2, 9))
    return v


def trial():
    rng = np.random.default_rng(77)
    count = 0
    for n in [4, 5, 6, 7, 9, 11, 14, 15, 16, 17, 21, 22, 25, 35, 44, 51, 70]:
        for k in range(32):
            u = 10 ** rng.uniform(-1.5, 0.9)
            L, R = sample(u, rng), sample(u, rng)
            phi = np.exp(1j * rng.random(n) * np.pi * 2)
            bends = many(n, rng)
            if not bends:
                continue
            d = graph(u, L, R, phi, bends)
            t = program(u, L, R, phi, bends)
            z = graph(u, L[:-1] + (1.0,), R[:-1] + (1.0,), np.ones(n), bends)
            assert abs(d - t) < 3e-8 * abs(d), (n, k, d, t)
            assert abs(d) <= abs(z) * (1 + 3e-8)
            count += 1
    print("PASS", count)


if __name__ == "__main__":
    trial()

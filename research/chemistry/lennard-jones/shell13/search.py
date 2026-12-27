"""Search numerically for a two-frequency certificate at order 13.

Run python3 search.py or python3 search.py output.npz [regularization].
The solver output only suggests rational parameters. See verify.py and
Shell13.lean for exact checks of the specific certificate in the note.
The underlying one-frequency method is due to sturdy4days.
"""

# Separated clipped axial motion with displaced spherical charges.
# This is a numerical search. Rational certification is separate.
import math
import sys

import clarabel as cb
import numpy as np
from scipy import sparse as sp
from scipy.optimize import minimize

R = 1.5
aims = {
    12: 37.96,
    13: 44.32,
    14: 47.84,
    15: 52.32,
    16: 56.81,
    17: 61.30,
    18: 66.52,
    19: 72.65,
}


def C(s):
    return (s**3 - 2) / s**7


def credit(s):
    return 4 * (1 / s**3 - 1 / s**6)


def S(f, z):
    return np.sinc(f / np.pi * np.sqrt(np.maximum(0, z)))


def tri(n):
    j, i = np.tril_indices(n)
    return i, j, np.where(i == j, 1.0, 2**0.5)


def svec(X):
    """Clarabel upper triangular entries scaled to preserve Frobenius products."""
    i, j, r = tri(X.shape[-1])
    return 0.5 * (X[..., i, j] + X[..., j, i]) * r


def smat(v, n):
    i, j, r = tri(n)
    m = np.zeros((n, n))
    m[i, j] = v / r
    m[j, i] = v / r
    return m


def lines(t, d):
    # The eight test curves in the order of the table in section 4.
    z = np.zeros_like(d)
    h = z + R
    return [
        (1, d, z, z),
        (1, h, h - d, h * (h - d)),
        (1, h, h, h * h),
        (1, h, z, z),
        (1, (d + h) / 2, (h - d) / 2, d * (h - d) / 2),
        (-1, h, d - h, h * (d - h)),
        (-1, d / 2, d / 2, d * d / 4),
        (-1, h, h, h * h),
    ][t]


def dom(t):
    return [
        (0, R),
        (0, R),
        (0, 14),
        (R, 14),
        (0, R),
        (R, 2 * R),
        (0, 2 * R),
        (2 * R, 14),
        (0, R),
        (R, 14),
    ][t]


def base_grid(t, n):
    a, b = dom(t)
    g = np.unique(
        np.clip(
            np.r_[
                np.linspace(a, min(b, 2.5), n + 1),
                [1, 1.25, 1.5, 2, 2.5, 3],
                np.arange(3, min(b, 8), 0.5),
            ],
            a,
            b,
        )
    )
    z = np.r_[np.linspace(0, 0.6, n + 1), [0.75, 1, 1.5, 2, 2.75, 3.5, 4, 6, 9, 16, 25]]
    x, y = np.meshgrid(g, z)
    return np.array([x.ravel(), y.ravel()]).T


def sqrs(t, x):
    d = x[:, 0]
    return d, np.maximum(1, (d if t < 8 else d - 0.5) ** 2) + x[:, 1]


class Gram:
    """One frequency. o shifts site charges and z shifts the fixed charges."""

    def __init__(self, f, r=0.5, nc=3):
        self.f = f
        self.o = np.array([-r, 0.0, r])
        self.z = np.r_[np.arange(nc), -np.arange(nc)] * 0.5
        self.n = 5 + nc
        self.nt = self.n * (self.n + 1) // 2
        self.p = np.eye(self.n)[[0, 1, 0]]
        self.q = np.eye(self.n)[2:5]
        self.b = np.tile(np.eye(self.n)[5:], (2, 1))
        self.H = self.b.T @ S(f, (self.z[:, None] - self.z) ** 2) @ self.b

    def coeff(self, t, d, s, m):
        o = self.o
        if t < 8:
            e, x, y, xy = lines(t, d)
            delta = o[:, None] - e * o[None, :]
            K = S(self.f, s[:, None, None] + 2 * d[:, None, None] * delta + delta**2)
            xx, yy, zz = [i[:, None, None] for i in (x, y, xy)]
            A = self.p.T @ K
            B = self.q.T @ K
            return svec((A + B * xx) @ self.p + (A * yy + B * zz) @ self.q)
        g = np.minimum(R, d)
        W = self.p + self.q * g[:, None, None]
        delta = o[:, None] - self.z[None, :]
        K = S(
            self.f,
            s[:, None, None]
            + 2 * (d - 0.5)[:, None, None] * (delta + 0.5)
            + (delta + 0.5) ** 2,
        )
        K0 = S(self.f, (o[:, None] - o[None, :]) ** 2)
        return svec(W.swapaxes(1, 2) @ (K @ self.b + 0.5 * K0 @ W) + self.H / (2 * m))


class Job:
    """Build the pair and site inequalities of sections 3–5 of the note."""

    def __init__(self, N=13, fr=(3.7,), L=None):
        self.N = N
        self.m = N - 2
        self.L = L if L is not None else aims[N]
        self.G = [Gram(f) if isinstance(f, (int, float)) else Gram(*f) for f in fr]
        self.dim = 6 + sum(g.nt for g in self.G)

    def coeff(self, t, X):
        d, s = sqrs(t, X)
        z = np.zeros_like(d)
        m = self.m
        L = self.L
        if t < 8:
            e, x, y, _xy = lines(t, d)
            V = np.column_stack(
                [
                    C(s) * d * (x - e * y),
                    C(s) * (s - d * d),
                    credit(s),
                    z - 2,
                    -x - y,
                    z,
                ]
            )
            B = z
        else:
            g = np.minimum(R, d)
            U = s + 2 * d
            C1 = C(s)
            C2 = C(U)
            V = np.column_stack(
                [
                    g * (C1 * (d - 0.5) + C2 * (d + 0.5)),
                    (C1 + C2) * (s - (d - 0.5) ** 2),
                    credit(s) + credit(U) - L / m,
                    z + (m - 1),
                    g * (m - 1),
                    z - 1,
                ]
            )
            B = 1 / m - 0.5 * (-C1 * (d - 0.5) + C2 * (d + 0.5))
        return np.column_stack([V] + [G.coeff(t, d, s, m) for G in self.G]), B

    def scores(self, t, X, V):
        A, B = self.coeff(t, X)
        return A @ V - B

    def decompose(self, V):
        k = 6
        for g in self.G:
            M = smat(V[k : k + g.nt], g.n)
            k += g.nt
            yield g, M

    def solve(self, groups, rep=True, reg=0.00001, limit=6.0):
        m = self.m
        L = self.L
        dim = self.dim
        cones = []
        As = []
        Bs = []
        obj = np.zeros(dim)
        obj[5] = 1
        npoints = 0

        def add(A, b, cone):
            cones.append(cone)
            As.append(sp.csc_matrix(A))
            Bs.append(np.ravel(b))

        for t, X in enumerate(groups):
            if X is None or len(X) == 0:
                continue
            A, B = self.coeff(t, X)
            if t < 8:
                A[:, 5] = -1 / (0.5 * (m - 1))
            npoints += len(B)
            add(A, B, cb.NonnegativeConeT(len(B)))
        # a,k,beta,u0,u1,theta in the linear positions
        U = np.eye(dim)
        a, k, b, u, v, slack = U[:6]
        br = (L / 8) / m if rep else 0.0
        r = 1 / m if rep else 1.0
        A = [a, -k, -b, -u, -(u + 1.5 * v), k - a, br * b - 1.5 * a, -slack]
        B = [1 / 3, 0, 0, -1e-5, -1e-5, 0.0, r - 0.5, 0.4]
        add(np.array(A), B, cb.NonnegativeConeT(len(B)))
        # (a + ray)^2 >= (a-2k-ray)^2 + ((1-a)/2)^2
        add(
            np.array([-a + br * b, -a + 2 * k - br * b, 0.5 * a]),
            [r, -r, 0.5],
            cb.SecondOrderConeT(3),
        )
        j = 6
        for g in self.G:
            add(-U[j : j + g.nt], np.zeros(g.nt), cb.PSDTriangleConeT(g.n))
            diag = np.sum(U[j : j + g.nt][tri(g.n)[0] == tri(g.n)[1]], axis=0)
            add(diag[None, :], [limit], cb.NonnegativeConeT(1))
            obj += reg * diag
            j += g.nt
        if hasattr(self, "extra") and len(self.extra):
            A, B = map(np.array, zip(*self.extra))
            add(A, B, cb.NonnegativeConeT(len(B)))
        Q = sp.csc_matrix((dim, dim))
        opts = cb.DefaultSettings()
        opts.verbose = False
        opts.tol_gap_abs = 1e-9
        opts.tol_gap_rel = 1e-9
        opts.tol_feas = 1e-9
        opts.max_iter = 150
        opts.max_threads = 1
        solver = cb.DefaultSolver(
            Q, obj, sp.vstack(As, format="csc"), np.hstack(Bs), cones, opts
        )
        sol = solver.solve()
        if str(sol.status) not in ["Solved", "AlmostSolved"]:
            raise RuntimeError(str(sol.status))
        return np.array(sol.x), np.array(sol.z)[:npoints]


def extra(j, v, log=False):
    m = j.m
    for x, y in [(0, 0), (0, R), (R, R)]:
        h = [np.array([0, 0, 0, -2, -(x + y), 0])]
        for g, M in j.decompose(v):
            p = g.p + x * g.q
            q = g.p + y * g.q
            c = p.T @ np.sign(p @ M @ q.T) @ q
            h.append(svec(c) / math.floor(9 * g.f))
        h = np.hstack(h)
        b = -0.00060
        if log:
            print("pair tail", x, y, "%.8f" % (h @ v))
        if h @ v > b - 1e-7:
            yield h, b
    for x in (0.0, R):
        h = [np.array([0, 0, -j.L / m, m - 1, x * (m - 1), 0])]
        for g, M in j.decompose(v):
            p = g.p + x * g.q
            c = g.H / (2 * m) + 0.5 * p.T @ S(g.f, (g.o[:, None] - g.o) ** 2) @ p
            W = p @ M @ g.b.T
            K = g.o[:, None] - g.z[None, :]
            for k in np.unique(K):
                c += (
                    np.sign(W[K == k].sum())
                    * (p.T @ (K == k) @ g.b)
                    / math.floor(g.f * 71**0.5)
                )
            h.append(svec(c))
        h = np.hstack(h)
        b = 1 / m - 0.00175
        if log:
            print("site tail", x, "%.8f" % (h @ v - 1 / m))
        if h @ v > b - 1e-7:
            yield h, b


def worst(j, t, x, y, v):
    a, b = dom(t)
    d = np.array([[x, y]])

    def fun(z):
        return -j.scores(t, z.reshape(1, 2), v)[0]

    ans = minimize(fun, d[0], bounds=[(a, b), (0, 120)], method="L-BFGS-B", tol=1e-11)
    return ans.x


def improve(j, reg=0.00001, steps=12):
    groups = [base_grid(t, 12) for t in range(10)]
    grids = [base_grid(t, 55) for t in range(10)]
    j.extra = []
    for it in range(steps):
        v, w = j.solve(groups, reg=reg)
        j.extra += list(extra(j, v))
        print("iterate", len(j.extra), it, v[:6], flush=True)
        v0 = v.copy()
        v0[5] = 0
        new = []
        errs = []
        b = 0
        for t in range(10):
            A = groups[t]
            Z = grids[t]
            W = w[b : b + len(A)]
            b += len(A)
            X = np.vstack([Z, A[W > 1e-6]])
            er = j.scores(t, X, v0)
            geom = []
            for k in np.argsort(-er)[:20]:
                if all(np.linalg.norm(X[k] - a) > 0.08 for a in geom):
                    geom.append(X[k])
            newpts = np.array([worst(j, t, *pt, v0) for pt in geom[:5]])
            err = j.scores(t, newpts, v0).max()
            errs.append(err)
            new.append(
                np.unique(
                    np.vstack([newpts, A[W > 1e-7], Z[np.argsort(-er[: len(Z)])[:18]]]),
                    axis=0,
                )
            )
        groups = new
        print("err", np.round(errs, 7), flush=True)
        if (
            it >= 3
            and max(max(errs[:8]) * 0.5 * (j.m - 1), max(errs[8:])) < v[5] + 1e-7
        ):
            break
    return v


def rnd(j, V):
    v = np.round(V[:6] * 1e6)
    v[0] += 8
    v[1] += 8
    v[2] -= 6
    v[5] = 0
    # trade some single-site margin against the 55 pairs
    v[3] += 85
    v = v / 1e6
    a, k, be, _u, _z, _ = v
    b = (
        np.ceil((max(0.5 - 1.5 * a, (1 - a) ** 2 / (16 * (a - k)) - k) + 1e-6) * 1e6)
        / 1e6
    )
    print(v, b, 1 - j.m * b - be * j.L / 8)
    params = [v]
    mats = []
    for g, M in j.decompose(V):
        w, U = np.linalg.eigh(M)
        print("eig", w.round(7))
        r = (U[:, w > 1e-6] * np.sqrt(w[w > 1e-6])).T
        r = np.round(r * 1e6).astype("int64")
        if len(r) > 3:
            print("CAUTION")
            r = r[-3:]
        r = np.pad(r, ((0, 3 - len(r)), (0, 0)))
        mats.append(r)
        params.append(svec(r.T @ r / 1e12))
        print("matrix", r)
    v = np.hstack(params)
    list(extra(j, v, True))
    for t in range(10):
        X = base_grid(t, 54)
        e = j.scores(t, X, v)
        geo = []
        for k in np.argsort(-e)[:12]:
            if all(np.linalg.norm(X[k] - a) > 0.075 for a in geo):
                geo.append(X[k])
        pts = np.array([worst(j, t, *pt, v) for pt in geo])
        vals = j.scores(t, pts, v)
        print(t, vals.max(), pts[vals.argmax()])
    return np.array(mats), v, b


if __name__ == "__main__":
    j = Job(13, [3.0, 3.9])
    v = improve(j, reg=float(sys.argv[2]) if len(sys.argv) > 2 else 0.0001)
    mats, V, b = rnd(j, v)
    if len(sys.argv) > 1:
        np.savez(sys.argv[1], V=V, v=v, mats=mats, b=b)

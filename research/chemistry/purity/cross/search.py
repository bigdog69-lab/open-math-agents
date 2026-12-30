"""Optional floating-point search for the integer certificates in this directory.

Run e.g. python3 search.py 5 34 on Linux with NumPy, SciPy and threadpoolctl.
The independent checkers do not depend on this program.
"""

import gc
import gzip
import itertools
import json
import operator
import resource
import sys
import time
from collections import defaultdict
from functools import lru_cache
from math import comb, sqrt
from pathlib import Path

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
from threadpoolctl import threadpool_limits

import verify as v

perms = list(itertools.permutations(range(3)))
maps = sorted(
    set(
        tuple(3 * i + j if d else 3 * j + i for i in r for j in c)
        for r, c, d in itertools.product(perms, perms, (0, 1))
    )
)

app = [operator.itemgetter(*p) for p in maps]


@lru_cache(400000)
def canon(D):
    return min(m(D) for m in app)


def parity(D):
    a, b, c, d, e, f, g, h, i = D
    return (b * (d + g) + c * (d + e + g + h) + e * g + f * (g + h)) % 2


def key(n, t, x, z, u):
    assert 0 <= x <= z <= t // 2 and t <= n
    m = n - t
    q = m + x
    w = m + z
    a = q - u
    b = w - u
    C = (t - x - z + u, b, x, a, u, t - x, z, t - z, m)
    return canon(C), (-1) ** ((a * b + t * (z - x) + parity(C)) % 2)


def wt(B, q, w, u):
    return comb(q, u) * comb(B - q, w - u)


def zlist(B, q, w, j):
    # Orthogonal basis of the q-to-w intertwining matrices. Monic up to a positive scale.
    # Z_u coefficient in (X-1)^j sum_i C(q-j,i)C(B-q-j,w-j-i) X^i
    # normalize by highest coefficient and use symmetric recurrence
    z = [comb(B - q - j, w - q)]
    c = j * (B + 1 - j)
    for u in range(q - 1, -1, -1):
        v = u + 1
        r = ((q - v) * (w - v) + v * (B - q - w + v) - c) * z[-1]
        if v < q:
            r -= (v + 1) * (B - q - w + v + 1) * z[-2]
        s, h = divmod(r, (q - u) * (w - u))
        assert h == 0
        z.append(s)
    return z[::-1]


@lru_cache(5000)
def rotation(B, q, w):
    assert q <= w and 2 * w <= B
    s = np.array([sqrt(wt(B, q, w, u)) for u in range(q + 1)])
    R = np.array([zlist(B, q, w, j) for j in range(q + 1)], dtype=float) / s
    R /= np.linalg.norm(R, axis=1)[:, None]
    assert np.max(abs(R @ R.T - np.eye(q + 1))) < 3.0e-13
    return R


RT = sqrt(2.0)


def ix(n):
    return [(a, b) for b in range(n) for a in range(b + 1)]


def pack(M):
    r = M.shape[-1]
    return np.stack([M[..., a, b] * (1 if a == b else RT) for a, b in ix(r)], axis=-1)


def full(x, r):
    y = np.zeros((*x.shape[:-1], r, r))
    for j, (a, b) in enumerate(ix(r)):
        y[..., a, b] = y[..., b, a] = x[..., j] / (1 if a == b else RT)
    return y


def qmat(r):
    q = np.ones((r, r)) / sqrt(r)
    for i in range(1, r):
        v = np.zeros(r)
        v[:i] = 1
        v[i] = -i
        q[:, i] = v / sqrt(i * i + i)
    return q


def rev(r):
    Q = qmat(r)
    z = len(ix(r))
    R = pack(Q.T @ full(np.eye(z), r) @ Q).T
    assert np.max(abs(R.T @ R - np.eye(z))) < 2.0e-12
    return R


class Pair:
    """Assemble the map with Frobenius scaling, keeping its discarded rows W."""

    def __init__(self, k):
        n = 2 * k
        self.k = k
        self.n = n
        self.T = time.time()
        cols = {}
        sizes = [[] for _ in range(4)]

        # Identify equal arrays and count multiplicities before rotating.
        def code(T):
            return cols.setdefault(T, len(cols))

        code(v.constant(n))
        code(v.constant(n, 1))
        code(v.constant(n, k))
        D = defaultdict(int)
        raw = []
        for t in range(n + 1):
            X = v.slots(n, t)
            m = n - t
            blocks = {}
            for j in range(m + X[-1] + 1):
                Y = [x for x in X if j <= x + m and (x * 2 != t or j % 2 == 0)]
                s = len(Y) - (j == m)
                if s:
                    sizes[s].append((t, j))
                if Y:
                    blocks[j] = Y
            for x, z in itertools.combinations_with_replacement(X, 2):
                q = m + x
                K = [key(n, t, x, z, u) for u in range(q + 1)]
                keys = np.array([code(d) for d, s in K])
                for i in keys:
                    D[i] += 1 if x == z else 2
                raw.append((t, x, z, keys, np.array([s for d, s in K]), blocks))
        d = np.sqrt([D[i] for i in range(len(cols))])
        self.d = d
        spec = {}
        self.sub = {}
        row = 0
        self.look = {}
        for r, labs in enumerate(sizes):
            w = r * (r + 1) // 2
            self.sub[r] = slice(row, row + w * len(labs))
            for t, j in labs:
                self.look[t, j] = slice(row, row + w)
                for i, ab in enumerate(ix(r)):
                    spec[t, j, ab[0], ab[1]] = row + i
                row += w
        self.cols = cols
        # At j=m project away the constant direction on the labels.
        # Use a Helmert basis so packed matrices still measure Frobenius norm.
        cut = row
        rot = {}
        self.cut = cut
        for t in range(n + 1):
            m = n - t
            r = len(v.slots(n, t))
            R = rev(r)
            for i, (a, b) in enumerate(ix(r)):
                arr = []
                for l, (c, e) in enumerate(ix(r)):
                    if c == 0:
                        J = row + e
                    else:
                        J = spec[t, m, c - 1, e - 1]
                    if abs(R[l, i]) > 1.0e-14:
                        arr.append((J, R[l, i]))
                rot[t, a, b] = arr
            row += r
        self.nb = row - cut
        # sparse matrix rows
        nv = sum(len(h) ** 2 for t, x, z, h, s, w in raw) + 500 * n * n
        idx = np.empty(nv, dtype=np.int32)
        pos = idx.copy()
        val = np.empty(nv)
        v0 = 0
        for t, x, z, h, s, bl in raw:
            m = n - t
            R = rotation(n + m, m + x, m + z)
            scale = np.array(s, dtype=float) * (1 if x == z else RT) / d[h]
            scale[h == 0] = 0.0
            for j in range(m + x + 1):
                if j not in bl or z not in bl[j] or x not in bl[j]:
                    continue
                a, b = bl[j].index(x), bl[j].index(z)
                for i, c in rot[t, a, b] if j == m else [(spec[t, j, a, b], 1.0)]:
                    u = slice(v0, v0 + len(h))
                    v0 += len(h)
                    idx[u] = i
                    pos[u] = h
                    val[u] = (c * scale) * R[j]
        L = sp.coo_matrix((val[:v0], (idx[:v0], pos[:v0])), shape=(row, len(d))).tocsr()
        L.eliminate_zeros()
        M = L[:cut, :]
        W = L[cut:, :]
        del L, idx, pos, val
        z = np.random.default_rng(152).normal(size=len(d))
        z[0] = 0
        assert max(abs(M.T @ (M @ z) + W.T @ (W @ z) - z)) < 1.0e-11
        self.M = M
        self.W = W
        A = np.eye(W.shape[0]) - (W @ W.T).toarray()
        self.A = la.inv(A, check_finite=False)
        self.MT = M.T
        self.WT = W.T
        print(
            "shape",
            k,
            M.shape,
            M.nnz,
            W.shape,
            W.nnz,
            "cond",
            round(np.linalg.norm(self.A, ord=np.inf), 4),
            "rss",
            resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
            "t",
            round(time.time() - self.T, 2),
            flush=True,
        )

    def correction(self, rhs):
        # Right inverse for M.T on the subspace with zero constant term.
        # Since M.T M = I-W.T W there, invert only I-W W.T.
        return self.M @ (rhs + self.WT @ (self.A @ (self.W @ rhs)))

    def objective(self, eta):
        b = np.zeros(len(self.d))
        b[2] = -((-1) ** self.k) / self.d[2]
        b[1] = -eta / self.d[1]
        return b

    def project(self, y, mu, just=False):
        z = np.zeros_like(y)
        mins = []
        for r in [1, 2, 3]:
            s = self.sub[r]
            v = y[s]
            if not len(v):
                continue
            if r == 1:
                mins.append(np.min(v))
                z[s] = np.maximum(v, mu)
            elif r == 2:
                a, b, c = v.reshape(-1, 3).T
                t = (a + c) * 0.5
                d = (a - c) * 0.5
                t2 = np.sqrt(d * d + 0.5 * b * b)
                lo = t - t2
                hi = t + t2
                mins.append(min(lo))
                ll = np.maximum(lo, mu)
                hh = np.maximum(hi, mu)
                w = (hh - ll) * 0.5 / np.maximum(t2, 1.0e-300)
                z[s] = np.stack(
                    [0.5 * (ll + hh) + d * w, b * w, 0.5 * (ll + hh) - d * w], axis=-1
                ).ravel()
            else:
                A = full(v.reshape(-1, r * (r + 1) // 2), r)
                e, R = np.linalg.eigh(A)
                mins.append(e.min())
                z[s] = pack(
                    (R * np.maximum(e, mu)[:, None, :]) @ R.transpose(0, 2, 1)
                ).ravel()
        return z, min(mins)

    def run(self, eta=0.01, mu=1.0e-5, mxit=4000, alpha=1.8, verbose=True, out=None):
        # Douglas-Rachford iteration on M.T x = b and the product of shifted cones.
        b = self.objective(eta)
        y = self.correction(b)
        if verbose:
            print("start", eta, mu, "res0", max(abs(self.MT @ y - b)), flush=True)
        start = time.time()
        for i in range(mxit + 1):
            x = y + self.correction(b - self.MT @ y)
            p, d = self.project(2 * x - y, mu)
            err = la.norm(x - p)
            if (
                i in (0, 4, 15, 31, 63, 127, 255)
                or i == mxit
                or (i + 1) % 500 == 0
                or err < mu
            ):
                _, v = self.project(x, mu)
                if verbose:
                    print(
                        "iter",
                        i,
                        "gap",
                        f"{err:.4g}",
                        "min",
                        f"{v:.4g}",
                        "aff",
                        f"{max(abs(b - self.MT @ x)):.2g}",
                        "norm",
                        f"{la.norm(x):.4g}",
                        "time",
                        round(time.time() - start, 3),
                        flush=True,
                    )
                if v > mu * 0.08:
                    if out:
                        np.savez(out, k=self.k, eta=eta, mu=mu, x=x, it=i, quality=v)
                    return x
            y += alpha * (p - x)
        return None


def decode(path, S):
    # Return to differences e_x - e_0 before rounding the dual weights.
    a = np.load(path)
    k = int(a["k"])
    n = 2 * k
    x = a["x"]
    eta = float(a["eta"])
    tags = [(t, j, G) for t in range(n + 1) for j, G in v.layout(n, t)]
    g = 0
    W = {}
    for r in [1, 2, 3]:
        for t, j, G in tags:
            if len(G) != r:
                continue
            b = r * (r + 1) // 2
            Y = full(x[g : g + b], r)
            g += b
            if j == n - t:
                u = qmat(r + 1)[1:, 1:]
                Y = u @ Y @ u.T
            W[t, j] = Y
    assert g == len(x)
    C = {
        (t, j, G[z], G[w]): round(float(W[t, j][z, w]) * S)
        for t, j, G in tags
        for z, w in ix(len(G))
    }
    return n, round(eta * S), C


def matrix_error(n, D):
    # Use the triangular elimination of Section 6 in reverse order.
    pos = {}
    a = defaultdict(float)
    delta = defaultdict(float)
    for t in range(n + 1):
        X = v.slots(n, t)
        m = n - t
        for x, z in itertools.combinations_with_replacement(X, 2):
            for u in range(m + x + 1):
                d, s = key(n, t, x, z, u)
                pos.setdefault(d, (t, x, z, u, s))

    def route(d, c):
        t, x, z, u, s = pos[d]
        a[t, x, z, u] += s * c

    # Reorder the assignment of symmetric boundary terms onto x=z=0.
    for t in range(n, -1, -1):
        for u in range(n - t + 1):
            d, s = key(n, t, 0, 0, u)
            pos[d] = (t, 0, 0, u, s)
    for d, c in D.items():
        route(d, c)
    for mode in [2, 1, 0]:
        for t in range(n, -1, -1):
            m = n - t
            X = v.slots(n, t)
            for x, z in itertools.combinations_with_replacement(X, 2):
                if (x > 0) + (z > 0) != mode:
                    continue
                q = m + x
                R = rotation(n + m, q, m + z)
                b = R @ np.array([a[t, x, z, u] for u in range(q + 1)])
                if x > 0:
                    c = b[m]
                    delta[t, m, 0, x] += c
                    delta[t, m, 0, z] += c
                    delta[t, m, 0, 0] -= c
                else:
                    b[m] += delta.pop((t, m, 0, z), 0.0)
                    s = b[m] / R[m, q]
                    b -= s * R[:, q]
                    b[m] = 0.0
                    if t > 0:
                        d, h = key(n, t, x, z, q)
                        tt, i, j, u, g = pos[d]
                        assert i == j == 0 and (z > 0 or tt == 0)
                        route(d, h * s)
                for j, coef in enumerate(b):
                    if j == m and not x:
                        continue
                    if 2 * z == t and j % 2:
                        continue
                    delta[t, j, x, z] += coef
    return delta


def margin(n, C, S):
    worst = 1.0e100
    for t in range(n + 1):
        for j, G in v.layout(n, t):
            M = np.array([[C[t, j, min(x, y), max(x, y)] / S for x in G] for y in G])
            worst = min(worst, np.linalg.eigvalsh(M).min())
    return worst


def trial(path, bits=98, iterations=3, write=True):
    S = 1 << bits
    n, eta, C = decode(path + ".npz", S)
    for it in range(iterations):
        w = margin(n, C, S)
        vals = list(C.values())
        ans, error, L = v.totals(n, S, -int(max(abs(h) for h in vals) * 5), iter(vals))
        ans[v.constant(n, n // 2)] += (-1) ** (n // 2) * S * S
        ans[v.constant(n, 1)] += eta * S
        ans.pop(v.constant(n))
        a = sum(map(abs, ans.values())) + error
        B = 4 * (1 + L) ** 3
        print(
            it,
            "pivot",
            L,
            "margin",
            w,
            "maxD",
            max(map(abs, ans.values())) / S**2,
            "need",
            B * a / S**2,
            "round",
            B * error / S**2,
            flush=True,
        )
        if w > 2 * B * a / S**2 and eta > 0:
            rec = dict(
                k=n // 2,
                scale=S,
                stability=eta,
                margin=int(w * 0.8 * S),
                coefficients=vals,
            )
            print("exact", v.verify(rec), flush=True)
            if write:
                Path("generated/" + path + ".json.gz").write_bytes(
                    gzip.compress(
                        json.dumps([rec], separators=(",", ":")).encode(), mtime=0
                    )
                )
            return rec
        if w < 0 and it:
            break
        delta = matrix_error(n, {key: -s / S**2 for key, s in ans.items()})
        assert set(delta) <= C.keys(), list(set(delta) - C.keys())[:6]
        for key, s in delta.items():
            C[key] += round(s * S / (1 if key[-1] == key[-2] else 2))


def family(K, tag="ep", eps=1.0 / 16, thresh=1.0e-6, limit=4400, bits=112):
    for k in K:
        assert 2 <= k <= 100
        path = tag + str(k)
        out = Path("generated/" + path + ".json.gz")
        if out.exists():
            continue
        start = time.time()
        rotation.cache_clear()
        canon.cache_clear()
        gc.collect()
        p = Pair(k)
        for mu in (thresh, thresh / 30):
            x = p.run(eta=eps, mu=mu, mxit=limit, out=path + ".npz")
            if x is not None:
                break
        del p
        gc.collect()
        if x is None:
            raise RuntimeError(f"no interior weights found for k={k}")
        r = trial(path, bits=bits)
        assert r is not None
        print("FINISHED", k, round(time.time() - start, 1), bool(r), flush=True)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("give one or more half sizes in the range 2..100")
    Path("generated").mkdir(exist_ok=True)
    with threadpool_limits(limits=1):
        family(list(map(int, sys.argv[1:])))

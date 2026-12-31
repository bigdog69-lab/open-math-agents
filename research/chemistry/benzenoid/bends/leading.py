"""Leading minors in Z[u]. Default is fraction-free elimination.
Set FAST=1 to use exact modular evaluation / interpolation in leading.cpp.
Use FAST=2 to compare the two outputs on every call.
"""

from basis import Poly
from functools import lru_cache
from math import prod
from pathlib import Path
import os

FAST = int(os.environ.get("FAST", 0))
assert FAST in (0, 1, 2)


def determinant(H):
    A = [r[:] for r in H]
    n = len(A)
    p = Poly(1)
    sign = 1
    for i in range(n):
        j = next((k for k in range(i, n) if A[k][i]), None)
        if j is None:
            return Poly()
        if j != i:
            A[i], A[j] = A[j], A[i]
            sign = -sign
        t = A[i][i]
        for h in range(i + 1, n):
            for k in range(i + 1, n):
                val = t * A[h][k] - A[h][i] * A[i][k]
                A[h][k], r = divmod(val, p)
                assert not r
        p = t
    return sign * p


def bareiss(H):
    A = [r[:] for r in H]
    n = len(H)
    p = Poly(1)
    out = []
    for i in range(n):
        t = A[i][i]
        out.append(t)
        if not t:
            for m in range(i + 2, n + 1):
                out.append(determinant([r[:m] for r in H[:m]]))
            break
        for h in range(i + 1, n):
            for k in range(i + 1, n):
                val = t * A[h][k] - A[h][i] * A[i][k]
                if val:
                    A[h][k], r = divmod(val, p)
                    assert not r
                else:
                    A[h][k] = Poly()
        p = t
    return out


@lru_cache(None)
def parameters(m, bits):
    from flint import fmpz

    assert m >= 2 and m & (m - 1) == 0
    lim = 1 << bits
    acc = 1
    primes = []
    roots = []
    for p in range((1 << 30) - m + 1, 1, -m):
        if not fmpz(p).is_prime():
            continue
        for k in range(2, p):
            t = pow(k, (p - 1) // m, p)
            if pow(t, m // 2, p) != 1:
                break
        assert 1 < t < p and pow(t, m // 2, p) == p - 1 and pow(t, m, p) == 1
        primes.append(p)
        roots.append(t)
        acc *= p
        if acc > lim:
            break
    assert acc > lim
    return primes, roots


@lru_cache(None)
def library():
    import ctypes as C

    f = C.CDLL(str(Path(__file__).resolve().with_name("libminors.so"))).minors
    u = C.POINTER(C.c_uint32)
    f.argtypes = [
        C.POINTER(C.c_int64),
        C.c_int,
        C.c_int,
        C.c_int,
        C.c_int,
        u,
        u,
        C.c_void_p,
        C.c_int,
    ]
    f.restype = C.c_int
    return f


def modular(A):
    import ctypes as C

    n = len(A)
    assert 1 <= n <= 44 and all(len(v) == n for v in A)
    # Multiplying the l1 row norms bounds every coefficient in every
    # leading determinant, even when there are identically zero rows.
    s = 1
    degree = 0
    bound = 1
    polys = []
    for row in A:
        r = [list(map(int, v)) for v in row]
        d = max(1, max(map(len, r)))
        degree += d - 1
        s = max(s, d)
        bound *= max(1, sum(sum(map(abs, c)) for c in r))
        polys.extend(r)
    m = 1 << max(1, degree.bit_length())
    bits = (2 * bound).bit_length()
    assert m > degree and m >= s
    if m > 4096 or bits > 2048 or any(abs(a) >= 1 << 63 for c in polys for a in c):
        return bareiss(A)
    data = [a for c in polys for a in c + [0] * (s - len(c))]
    assert len(data) == n * n * s
    primes, roots = parameters(m, bits)
    k = len(primes)
    stride = len(str(bound)) + 3
    buf = C.create_string_buffer(stride * n * m)
    vec = C.c_uint32 * k
    rc = library()(
        (C.c_int64 * len(data))(*data), n, s, m, k, vec(*primes), vec(*roots), buf, stride
    )
    assert rc == 0
    b = buf.raw
    res = []
    for i in range(n):
        block = [
            int(b[j : j + stride].split(b"\0", 1)[0])
            for j in range(i * m * stride, (i + 1) * m * stride, stride)
        ]
        assert all(abs(c) <= bound for c in block)
        res.append(Poly(block))
    return res


def leading(A):
    if not FAST:
        return bareiss(A)
    C = modular(A)
    if FAST == 2:
        assert C == bareiss(A)
    return C

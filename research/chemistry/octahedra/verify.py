"""Verify a Cohn-Elkies certificate for translates of a regular octahedron.

Python 3.10+, NumPy. Only integer arithmetic enters the two sign checks.
The only use of decimal arithmetic is the optional display of the result.
"""
from fractions import Fraction
from itertools import product, permutations
from math import comb, factorial
from pathlib import Path
import sys
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be on")

SIDES = list(product((0, 1), repeat=3))
DIRECTIONS = np.array(SIDES, dtype=np.int64)
LIMIT = 2**61


def signature(p):
    return tuple(sorted(map(abs, p), reverse=True))


def read(file):
    entries = {}
    for line in Path(file).read_text(encoding="ascii").splitlines():
        a, b, c, m = map(int, line.split())
        p = a, b, c
        assert p == signature(p) and p not in entries
        assert abs(m) < 2**41
        entries[p] = m
    assert entries and min(entries) == (0, 0, 0)
    return entries


def mass(entries):
    """The integral of the spline and its value at zero, with no scaling."""
    total, origin = 0, 0
    for p, v in entries.items():
        multiplicity = len(set(permutations(p))) * 2**sum(x > 0 for x in p)
        total += v * multiplicity
        if p[0] <= 1:
            origin += v * multiplicity * 4**p.count(0)
    return total, Fraction(origin, 216)


def split_axis(A, axis):
    """Bisection on one tensor axis, parent by parent. Round down."""
    a = A.swapaxes(axis, -1)
    n = a.shape[-1]
    children = np.empty((len(a), 2) + a.shape[1:], dtype=np.int64)
    for j in range(n):
        children[:, 0, ..., j] = a[..., 0]
        children[:, 1, ..., n - 1 - j] = a[..., -1]
        if j + 1 < n:
            a = (a[..., 1:] + a[..., :-1]) >> 1
    return children.reshape((-1,) + A.shape[1:]).swapaxes(axis, -1)


def tensor_check(A, ordered=False, label="tensor"):
    """Certify a nonnegative tensor polynomial on a cube.

    With ordered=True the input must be symmetric in the three variables.
    In that case only points x >= y >= z need to be covered.
    """
    assert A.ndim == 3 and len(set(A.shape)) == 1 and A.dtype == np.int64
    assert -LIMIT < A.min() and A.max() < LIMIT
    if ordered:
        assert np.array_equal(A, A.swapaxes(0, 1))
        assert np.array_equal(A, A.swapaxes(1, 2))
    stack = [(A[None, ...], np.zeros((1, 3), dtype=np.int64), 0)]
    count, height = 0, 0
    while stack:
        B, idx, depth = stack.pop()
        if depth > 32:
            raise RuntimeError("Unresolved tensor subdivision")
        assert len(idx) == len(B)
        count += len(B)
        height = max(depth, height)
        keep = B.min(axis=(1, 2, 3)) < 0
        if not keep.any():
            continue
        B, idx = B[keep], idx[keep]
        corners = B[:, ::B.shape[1]-1, ::B.shape[2]-1, ::B.shape[3]-1]
        if corners.min() < 0:
            pos = np.unravel_index(corners.argmin(), corners.shape)
            point = tuple(map(int, idx[pos[0]] + pos[1:]))
            raise ValueError((label, "unresolved corner", point, 2**depth, int(corners[pos])))
        for off in range(0, len(B), 5):
            r = idx[off:off+5]
            pieces = B[off:off+5]
            for axis in (1, 2, 3):
                pieces = split_axis(pieces, axis)
            ids = (2*r[:, None, :] + DIRECTIONS).reshape(-1, 3)
            mask = np.ones(len(ids), dtype=bool)
            if ordered:
                mask = (ids[:, 0] >= ids[:, 1]) & (ids[:, 1] >= ids[:, 2])
            bad = mask & (pieces.min(axis=(1, 2, 3)) < 0)
            count += int(mask.sum() - bad.sum())
            height = max(height, depth+1)
            if bad.any():
                stack.append((pieces[bad], ids[bad], depth+1))
    return height, count


def frequency(entries):
    """Bernstein lower bounds for the trigonometric polynomial in cosine variables."""
    m = max(p[0] for p in entries)
    assert 1 <= m <= 32
    n = m + 1
    D = np.array([comb(m, i) for i in range(n)], dtype=object)
    T = np.zeros((n, n), dtype=object)
    for i, j in product(range(n), repeat=2):
        T[i, j] = sum((-1)**(j-k) * comb(2*j, 2*k) * comb(m-j, i-k)
                      for k in range(min(i, j)+1))
    V = np.zeros((n, n, n), dtype=object)
    for p, a in entries.items():
        for q in set(permutations(p)):
            V[q] = a * 2**sum(t > 0 for t in p)
    for _ in range(3):
        V = V.transpose(1, 2, 0) @ T.T
    denom = D[:, None, None] * D[None, :, None] * D[None, None, :]
    V = V // denom
    # Divide all lower coefficients by one positive power of two, rounding down.
    while V.min() <= -LIMIT or V.max() >= LIMIT:
        V = V // 2
    assert -LIMIT < V.min() and V.max() < LIMIT
    a, b = tensor_check(V.astype(np.int64), ordered=True, label="frequency")
    print("Fourier OK", "degree", m, "depth", a, "boxes", b, flush=True)

# The tetrahedron controls have total degree 9.
CUBIC = list(product(range(4), repeat=3))
ALL = [(a, b, c, 9-a-b-c)
       for a in range(10) for b in range(10-a) for c in range(10-a-b)]
INDEX = {x: i for i, x in enumerate(ALL)}
DEN = np.array([factorial(9) // (factorial(i)*factorial(j)*factorial(k)*factorial(l))
                for i, j, k, l in ALL], dtype=np.int64)
VERTICES = [i for i, x in enumerate(ALL) if max(x) == 9]


def simplex_transform(tet):
    """Rows express simplex control values in terms of cubic tensor controls."""
    A = np.zeros((len(ALL), len(CUBIC)), dtype=np.int64)
    for n, ijk in enumerate(CUBIC):
        p = {(0, 0, 0, 0): 1}
        for axis, j in enumerate(ijk):
            p = {key: v * comb(3, j) for key, v in p.items()}
            for bit in [1]*j + [0]*(3-j):
                r = {}
                for k in range(4):
                    if tet[k][axis] == bit:
                        for key, v in p.items():
                            e = list(key)
                            e[k] += 1
                            u = tuple(e)
                            r[u] = r.get(u, 0) + v
                p = r
        for key, v in p.items():
            A[INDEX[key], n] = v
    assert A.min() == 0 and np.array_equal(A.sum(axis=1), DEN)
    return A


def edge_map(i, j):
    """Move vertex i halfway to vertex j, using the blossom."""
    I = np.zeros((len(ALL), 10), dtype=np.int64)
    W = np.zeros_like(I)
    for t, u in enumerate(ALL):
        for k in range(u[i]+1):
            q = list(u)
            q[i] -= k
            q[j] += k
            I[t, k] = INDEX[tuple(q)]
            W[t, k] = comb(u[i], k) << (9-u[i])
    assert np.all(W.sum(axis=1) == 512)
    return I, W


def tetrahedra():
    a, b, c = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    d, e, f = (0, 1, 1), (1, 0, 1), (1, 1, 0)
    yield (d, e, f, (1, 1, 1))
    cycle = (b, c, e, f, b)
    for v, w in zip(cycle, cycle[1:]):
        yield (a, d, v, w)


def tetra_check(v, tet, edges, label):
    assert -2**50 < v.min() and v.max() < 2**50
    todo = [(v, tet, 0)]
    worst, count = 0, 0
    while todo:
        P, s, depth = todo.pop()
        count += 1
        worst = max(worst, depth)
        if P.min() >= 0:
            continue
        if P[VERTICES].min() < 0 or depth > 75:
            w = int(P[VERTICES].argmin())
            raise ValueError((label, "unresolved tetrahedron", s[3-w], 2**depth, int(P[VERTICES[w]])))
        assert count < 1000000
        _, a, b = max((sum((x-y)**2 for x, y in zip(s[i], s[j])), i, j)
                      for i in range(4) for j in range(i))
        for i, j in ((a, b), (b, a)):
            index, w = edges[i, j]
            q = (P[index] * w).sum(axis=1) >> 9
            vertices = [tuple(2*x for x in t) for t in s]
            vertices[i] = tuple(x+y for x, y in zip(s[i], s[j]))
            todo.append((q, vertices, depth+1))
    return worst, count


def physical(entries):
    """Certify -216 f >= 0 in the positive octant with coordinate sum >= 18."""
    m = max(p[0] for p in entries)
    T = np.array([[1, 4, 1, 0], [0, 4, 2, 0], [0, 2, 4, 0], [0, 1, 4, 1]], dtype=np.int64)
    tet = list(tetrahedra())
    transforms = [simplex_transform(s) for s in tet]
    edges = {(i, j): edge_map(i, j) for i in range(4) for j in range(4) if i != j}
    stats = [0]*6
    table = np.zeros((m+5,)*3, dtype=np.int64)
    for p, a in entries.items():
        for q in set(permutations(p)):
            for x in product(*(({k, -k} if k <= 1 else {k}) for k in q)):
                table[tuple(k+1 for k in x)] = -a
    for i in range(m+2):
        for j in range(i+1):
            for k in range(j+1):
                n = 18-i-j-k
                if n >= 3:
                    continue
                stats[0] += 1
                C = table[i:i+4, j:j+4, k:k+4]
                for _ in range(3):
                    C = C.transpose(1, 2, 0) @ T.T
                if C.min() >= 0:
                    stats[1] += 1
                    continue
                if n <= 0:
                    d, cnt = tensor_check(C, label=(i, j, k))
                    stats[2] += cnt
                    stats[3] = max(d, stats[3])
                else:
                    assert n in (1, 2)
                    assert int(DEN.max()) * (216 * 2**41) < 2**63
                    for l in range(1 if n == 2 else 5):
                        v = (transforms[l] @ C.ravel()) // DEN
                        d, cnt = tetra_check(v, tet[l], edges, (i, j, k, l))
                        stats[4] += cnt
                        stats[5] = max(d, stats[5])
    print("Physical OK", "cells, immediate, boxes, depth, tetrahedra, depth", stats, flush=True)


def verify(path):
    entries = read(path)
    n, v = mass(entries)
    assert n > 0 and v > 0
    print("Integral", n, "value at origin", v, flush=True)
    frequency(entries)
    physical(entries)
    upper = 972*v/n
    print("Upper bound", upper, "approximately", float(upper), flush=True)


if __name__ == "__main__":
    verify(sys.argv[1])

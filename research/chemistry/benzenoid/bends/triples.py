"""Three-column sign checks, including a bend half followed by two straight columns.
Run with Python 3.10+ and python-flint. Keep assertions enabled.
"""

from itertools import product
from math import lcm
import sys
from basis import Poly, S, I, conj, nonneg, R, T
from boundary import U, K, D, trim
from steps import pick, components
from leading import leading
from reach import verify, unique, C
from special import s2, s3, verify_special
import third

H = unique(s2 + s3)
assert len(H) == 282


def pieces(L):
    def make(idx):
        return [[sum((S[i][k] * L[k][j] for k in idx), Poly()) for j in I] for i in I]

    a = third.A
    B = make([i for i in I if i not in a and conj(i) not in a])
    G = make(a)
    Gbar = make([conj(i) for i in a])
    assert all(
        nonneg(B[i][j]) and B[i][j] == B[conj(i)][conj(j)] and G[i][j] == Gbar[conj(i)][conj(j)]
        for i, j in product(I, repeat=2)
    )
    return B, G


def setting(L):
    B, G = pieces(L)
    if L is U:
        rows = [0, 1, 8, 9, 10, 12, 13]
        cols = [0, 1, 3, 8, 9, 10, 12, 13]
        assert all(D[j] != 2 or not G[i][j] for i, j in product(I, repeat=2))
        assert not any(any(row) for row in pieces(K)[1])
    else:
        assert L is T and B == third.B and G == third.G
        rows = cols = R
    assert all(not G[i][j] or (i in rows and j in cols) for i, j in product(I, repeat=2))
    return B, G, rows, cols


def interpolation():
    for h in range(10):
        for k in range(5):
            w = [row[k] / j**h for row, j in zip(third.coeff, third.a)]
            d = lcm(*(a.denominator for a in w))
            yield (h, k), [int(x * d) for x in w]


weights = dict(interpolation())


def positive(V, h, proper):
    for k in range(5):
        z = sum((x * w for x, w in zip(V, weights[h, k])), Poly())
        if not nonneg(z) or (proper and k == 0 and not z):
            raise ValueError("three", k, h, proper, z.degree())


def verify3(p, q, setup):
    B, G, rows, cols = setup
    left = [j for j in cols if p[j]]
    right = [i for i in rows if q[i]]
    m = len(right)

    def graph(a):
        X = [[Poly() for _ in left + right] for _ in left + right]
        for h, i in enumerate(right):
            for k, j in enumerate(left, m):
                b = B[i][j] * (1 if i < 8 and j < 8 else 2)
                g = G[i][j] * 2
                X[h][h] += (b + g) * p[j]
                X[h][k] = -(b + g * a) * p[j]
                X[k][k] += (b + g) * q[i] * a
                X[k][h] = -(b * a + g) * q[i]
        return X

    grids = [graph(a) for a in third.a]
    sizes = []
    for idx in components(grids):
        if len(idx) < 2:
            h = idx[0]
            assert all(not Z[h][h] for Z in grids)
            continue
        sizes.append(len(idx))
        nr = sum(i < m for i in idx)
        V = [leading(pick(Z, idx)) for Z in grids]
        for k, v in enumerate(zip(*V), 1):
            positive(v, max(0, k - nr), k < len(idx))
    return sum(sizes)


def triples(mix):
    if mix:
        for p, q in product(H, C[1]):
            yield p, q
    else:
        seen = set()
        for p, q in product(C[1], unique(x for j in (1, 3, 5, 6) for x in C[j])):
            tag = tuple(sorted([trim(p), trim(q)]))
            if tag in seen:
                continue
            seen.add(tag)
            yield p, q


def run3(mode):
    count = 0
    mixed = mode == "mixed"
    setup = setting(U if mixed else T)
    for p, q in triples(mixed):
        extended = not mixed and q in C[1]
        trial = (setup[0], setup[1], R + [3], R + [3]) if extended else setup
        try:
            size = verify3(p, q, trial)
        except (AssertionError, ValueError) as ex:
            print("FAILED", count, mode, ex, flush=True)
            raise
        print(mode, count, size, flush=True)
        count += 1
    assert count == dict(mixed=4794, straight=918)[mode]
    print("Verified", count, "triples in", mode)


if __name__ == "__main__":
    assert sys.argv[1] in ("mixed", "straight")
    print("Verified", verify(), "block inputs", flush=True)
    verify_special()
    run3(sys.argv[1])

"""Read conventional space groups. Translation components have denominator 12.
No dependency on an external crystallographic library for the bound.
The optional --compare command checks the identification against spglib.
"""

from itertools import product
from pathlib import Path
import sys

I = (1, 0, 0, 0, 1, 0, 0, 0, 1)
zero = (0, 0, 0)
twins = {95: 91, 153: 151, 170: 169, 96: 92, 179: 178, 181: 180, 212: 213}
# A mirror of an investigated setting is checked by conjugation.
# Use the translation-lattice estimate for the small point groups.
# Four layer counts have short geometric proofs in the article.
small = {*range(1, 47), *range(75, 83), *range(143, 147)}
layers = {163, 165, 166, 182}
axes = sorted(set(range(1, 231)) - small - set(twins))
numbers = sorted(set(axes) - layers)
hexagonal = range(143, 195)


def layer_actions(n, G):
    # Check the layer data used by the two hand calculations.
    step = {(R[8], t[2]) for R, t in G}
    horizontal = {(R, t) for R, t in G if R[8] == 1 and t[2] == 0}
    rot = (0, -1, 0, 1, -1, 0, 0, 0, 1)
    assert (rot, zero) in horizontal
    assert len(step) * len(horizontal) == len(G)
    assert all(R[2] == R[5] == R[6] == R[7] == 0 and abs(R[8]) == 1 for R, t in G)
    if n == 166:
        assert len(horizontal) == 6 and len(step) == 6
        for a, b, c, d in ((-1, 1, 0, 1), (1, 0, 1, -1), (0, -1, -1, 0)):
            assert ((a, b, 0, c, d, 0, 0, 0, 1), zero) in horizontal
    else:
        assert len(horizontal) == 3 and len(step) == 4


def mat(A, v):
    return tuple(sum(x * y for x, y in zip(A[i : i + 3], v)) for i in (0, 3, 6))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def mul(A, B):
    return tuple(
        sum(A[i + k] * B[j + 3 * k] for k in range(3)) for i in (0, 3, 6) for j in range(3)
    )


def tr(A):
    return tuple(A[i + j] for i in range(3) for j in (0, 3, 6))


def compose(g, h):
    R, t = g
    A, b = h
    return (mul(R, A), tuple(i % 12 for i in add(mat(R, b), t)))


def group(gen):
    U = {(I, zero)}
    todo = list(U)
    while todo:
        a = todo.pop()
        for b in gen:
            c = compose(a, b)
            if c not in U:
                U.add(c)
                todo.append(c)
                assert len(U) <= 192
    return U


def parameters(n):
    if n in small:
        return []
    if n >= 195:
        return [I]
    xy = (1, 0, 0, 0, 1, 0, 0, 0, 0)
    if n <= 74 and n != 70:
        return [
            (1, 0, 0, 0, 0, 0, 0, 0, 0),
            (0, 0, 0, 0, 1, 0, 0, 0, 0),
            (0, 0, 0, 0, 0, 0, 0, 0, 1),
        ]
    if n == 70:
        return [I, xy, (1, 0, 0, 0, 0, 0, 0, 0, 0)]
    if n in hexagonal:
        xy = (2, -1, 0, -1, 2, 0, 0, 0, 0)
    return [xy, (0, 0, 0, 0, 0, 0, 0, 0, 1)]


def read():
    lines = Path(__file__).with_name("groups.txt").read_text().splitlines()
    G = {}
    for i in lines:
        if not i or i.startswith("#"):
            continue
        if i.startswith("group"):
            _, n, hall, label, c = i.split()
            n = int(n)
            assert n not in G
            G[n] = (int(hall), label, int(c), [])
        else:
            a = tuple(map(int, i.split()))
            assert len(a) == 12
            G[n][3].append((a[:9], a[9:]))
    assert sorted(G) == list(range(1, 231))
    return G


def load(n):
    hall, label, order, gen = read()[n]
    data = group(gen)
    assert len(data) == order
    H = parameters(n)
    for R, t in data:
        assert all(0 <= x < 12 for x in t)
        assert max(map(abs, R)) <= 1
        assert all(sum(abs(i) for i in R[j : j + 3]) <= 2 for j in range(0, 9, 3))
        for B in H:
            assert mul(tr(R), mul(B, R)) == B
    return sorted(data), H


def compare(n, S):
    import spglib as sg

    hall, label, _, _ = read()[n]
    g = sg.get_spacegroup_type(hall)
    assert g.number == n and g.international_short == label
    d = sg.get_symmetry_from_database(hall)
    G = set()
    for A, x in zip(d["rotations"], d["translations"]):
        t = tuple(int(round(12 * f)) for f in x)
        assert all(abs(12 * f - y) < 1e-9 for f, y in zip(x, t))
        G.add((tuple(map(int, A.flat)), t))
    assert S == G


def rank(rows):
    """Exact row rank, with six independent coordinates per symmetric matrix."""
    from fractions import Fraction

    pivots = {}
    for row in rows:
        w = list(map(Fraction, row))
        for j, x in enumerate(w):
            if not x:
                continue
            if j not in pivots:
                pivots[j] = [y / x for y in w]
                break
            w[:] = [u - x * y for u, y in zip(w, pivots[j])]
    return len(pivots)


def complete_metrics(G, H):
    ix = (0, 1, 2, 4, 5, 8)
    basis = [tuple(int(k in (i, 3 * (i % 3) + i // 3)) for k in range(9)) for i in ix]
    constraints = []
    for R in {R for R, t in G}:
        maps = [mul(tr(R), mul(B, R)) for B in basis]
        constraints.extend([A[k] - B[k] for A, B in zip(maps, basis)] for k in ix)
    assert rank([[B[k] for k in ix] for B in H]) == len(H) == 6 - rank(constraints)


def check(external=False):
    from itertools import permutations

    for n, (hall, label, c, gen) in read().items():
        G, H = load(n)
        S = set(G)
        if n not in small:
            complete_metrics(G, H)
        if n in layers:
            layer_actions(n, G)
        assert all(len(g[0]) == 9 and len(g[1]) == 3 for g in G)
        for A in {r for r, t in G}:
            assert any(mul(A, B) == I for B, b in G)
        for g in G:
            for h in G:
                assert compose(g, h) in S
        if n == 70:
            for A, t in G:
                for s in permutations(range(3)):
                    assert (
                        tuple(A[3 * i + j] for i in s for j in s),
                        tuple(t[i] for i in s),
                    ) in S
        if n in twins:
            A = load(twins[n])[0]
            assert {(R, tuple(-x % 12 for x in t)) for R, t in A} == S
        if external:
            compare(n, S)
        a = len({R for R, t in G})
        assert (a <= 4) == (n in small)
        print(
            "group",
            n,
            label,
            "Hall",
            hall,
            "operations",
            c,
            "orientations",
            a,
            "generators",
            len(gen),
        )


if __name__ == "__main__":
    assert __debug__
    assert sys.argv[1:] in ([], ["--compare"])
    check(bool(sys.argv[1:]))

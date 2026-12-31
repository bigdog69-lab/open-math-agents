"""Weighted sign checks for all two- and three-column steps.
Run with Python 3.10+ and python-flint. Keep assertions enabled.
"""

from basis import pre_rays, reduced, initial, R, Poly, nonneg
from boundary import mid, trim
from reach import C, E, unique, verify
from special import p1, p2, p3, s2, s3, verify_special
from leading import leading
from itertools import product
import sys


def early(p, q):
    G = initial(p, q)
    indices = [0, 1, 2, 3] + [4 + h for h, j in enumerate(R) if q[j]]
    return pick(G, indices)


def pick(G, I):
    return [[G[i][j] for j in I] for i in I]


def ordinary():
    seen = set()
    for i in (1, 3, 4, 5, 6):
        for j in (1, 3, 5, 6):
            for p, q in product(C[i], C[j]):
                key = tuple(sorted([trim(p), trim(q)]))
                if key in seen:
                    continue
                seen.add(key)
                yield "center", p, q, reduced
    for i in range(7):
        for j in (1, 3, 5, 6):
            if i + j < 2:
                continue
            for p, q in product(E[i], C[j]):
                key = tuple(sorted([trim(p), trim(q)]))
                if key in seen:
                    continue
                seen.add(key)
                yield "end", p, q, reduced
    for p, q in product(pre_rays(), unique(x for j in (3, 5, 6) for x in C[j])):
        yield "early", p, q, early


def links():
    for p, q in product(unique(p1 + p2 + p3 + C[4] + C[5] + C[6] + E[5]), s2):
        yield "half2", p, q, mid
    for p, q in product(unique(p1 + p2 + C[3] + C[4] + C[5] + C[6] + E[3] + E[4] + E[5]), s3):
        yield "half3", p, q, mid


def components(graphs):
    # Apart from a row scaling, graphs are Hermitian at unit phases.
    # Zero entries at every interpolation point are identically zero.
    n = len(graphs[0])
    todo = set(range(n))
    while todo:
        stack = [todo.pop()]
        part = []
        while stack:
            j = stack.pop()
            part.append(j)
            for k in range(n):
                if k in todo and any(G[j][k] or G[k][j] for G in graphs):
                    todo.remove(k)
                    stack.append(k)
        yield sorted(part)


def verify2(G):
    # Every block has row sum zero. Ground one vertex to remove
    # the constant vector, proving positivity on its complement.
    assert all(not sum(row, Poly()) for row in G)
    rank = 0
    for group in components([G]):
        if len(group) < 2:
            continue
        c = pick(G, group[:-1])
        for i, v in enumerate(leading(c)):
            if not (v and nonneg(v)):
                raise ValueError("two", i, len(group), v.degree())
            rank += 1
    return rank


def run2(mode):
    count = 0
    for name, p, q, f in links() if mode == "half" else ordinary():
        try:
            rank = verify2(f(p, q))
        except (ValueError, AssertionError) as ex:
            print("FAILED", count, name, ex, flush=True)
            raise
        print(name, count, rank, flush=True)
        count += 1
    assert count == dict(half=32172, ordinary=6252)[mode]
    print("Verified", count, "pairs in", mode)


if __name__ == "__main__":
    assert sys.argv[1] in ("half", "ordinary")
    print("Verified", verify(), "block inputs", flush=True)
    verify_special()
    run2(sys.argv[1])

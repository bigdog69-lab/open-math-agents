"""Recompute the twelve-site minimum on every marked class of specified orders."""

from collections import Counter
from sys import argv

from analyze import dual, profile
from lattice import classify, net


def end_distance(g, D):
    d, f = dual(g)
    tips = {i for i, r in enumerate(f) if len(r) == 5 and sum(D[v] for v in r) == 1}
    assert len(tips) == 4
    ends = []
    for i in tips:
        k = [D[v] for v in f[i]].index(1)
        a, b = [d[i][(k + j) % 5] for j in (-2, 1)]
        assert all(len(d[t]) == 5 and t not in tips for t in (a, b))
        assert b not in d[a]
        ends.append([a, b])
    assert len(set(sum(ends, []))) == 8
    score = profile(d)[0]
    rows = []
    for x in ends:
        tree = {v: 0 for v in x}
        q = x[:]
        for v in q:
            for j in d[v]:
                if j not in tree:
                    tree[j] = tree[v] + 1
                    q.append(j)
        rows.append([min(tree[y] for y in w) for w in ends])
    # A half-period takes a two-set to its complement.
    for i, j in [(1, 2), (1, 3), (2, 3)]:
        assert rows[i][j] == rows[0][6 - i - j]
    m = min(rows[0][1:])
    assert score == 4 + 2 * m
    return score


if __name__ == "__main__":
    for h in range(3, int(argv[1]) + 1):
        counts = Counter(end_distance(*net(*hs[0])) for hs in classify(h).values())
        print(
            12 * (h - 1), sum(counts.values()), dict(sorted(counts.items())), flush=True
        )

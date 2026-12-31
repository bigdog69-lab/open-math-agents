"""Cross-check the generator pair lists against the grouping rules.
Lengths through 32 include both parities beyond all cutoffs.
See the proof for arbitrary lengths.
"""

from basis import S, pre_rays, I, nonneg, conj, R, T
from boundary import U, trim
from steps import ordinary, links
from triples import triples, setting
from reach import C, E, unique
from special import s2, s3, p1, p2, p3, advance
from far import ends
from itertools import product
from collections import Counter

assert __debug__
cache = {}
codes = {}


def identity(v):
    t = id(v)
    if t not in cache:
        vkey = trim(v)
        cache[t] = (v, codes.setdefault(vkey, len(codes)))
    return cache[t][1]


def pair(p, q):
    a, b = identity(p), identity(q)
    return (a, b) if a <= b else (b, a)


# The residual from the optional prefix has no entries at these positions.
assert [i for i in I if not all(nonneg(t) for t in S[i])] == [10, 12, 13, 16, 18, 19]
assert {i for v in pre_rays() for i in I if v[i]} == {0, 1, 3, 9, 10, 12, 15, 16, 18}
for L in [T, U]:
    b, g, rows, cols = setting(L)
    assert all(
        not v or j in rows and i in cols for j, row in enumerate(g) for i, v in enumerate(row)
    )
    assert all(i < 8 or conj(i) not in rows for i in rows)
    assert all(i < 8 or conj(i) not in cols for i in cols)
# At a triple we may add an index on both sides, provided the swapped
# copy shares only the neutral part.
assert 3 not in R and conj(3) == 3
counts = Counter()
center = set()
early = set()
half = set()
for name, p, q, f in ordinary():
    counts[name] += 1
    if name == "early":
        early.add((identity(p), identity(q)))
    else:
        center.add(pair(p, q))
for name, p, q, f in links():
    counts[name] += 1
    half.add((identity(p), identity(q)))
for k in (3, 4):
    for p, q in product(advance(ends(), k), s2):
        counts["far"] += 1
        half.add((identity(p), identity(q)))
mixed = {(identity(p), identity(q)) for p, q in triples(True)}
straight = {pair(p, q) for p, q in triples(False)}
counts["mixed"] = len(mixed)
counts["straight"] = len(straight)


def covered(index, left, right, either=False):
    for p, q in product(left, right):
        assert (pair(p, q) if either else (identity(p), identity(q))) in index


def left(k):
    assert k >= 1
    return C[min(k, 6)]


def end(k):
    assert k >= 0
    return E[min(k, 6)]


def last(k, is_end=False):
    for h in (s2, s3):
        if is_end:
            assert k >= 3
            group = advance(ends(), k) if k < 5 and h is s2 else end(k)
        else:
            group = {1: p1, 2: p2}.get(k, p3 if h is s2 and k == 3 else left(k))
        covered(half, group, h)


for s in range(2, 33):
    # Gap of s singles between two bends.
    if s == 3:
        for h in (s2, s3):
            covered(mixed, h, left(1))
        first = 2
    else:
        last(s - 1)
        first = 1
        if s % 2:
            covered(straight, left(1), left(s - 4), True)
            first += 3
    last(s - 1)
    for j in range(first, s - 1, 2):
        covered(center, left(j), left(s - j - 2), True)
    assert (s - 1 - first) % 2 == 0
    if s >= 4:
        # Gap of s singles between end and first bend.
        last(s - 1, True)
        first = 0 if s % 2 else -1
        for j in range(first, s - 1, 2):
            if j < 0:
                covered(early, pre_rays(), left(s - 1))
            else:
                covered(center, end(j), left(s - j - 2), True)
        assert (s - 1 - first) % 2 == 0
for name, count in sorted(counts.items()):
    print(name, count)
assert sum(counts.values()) == 45696
print("PASS. All requested pairs for gaps through 32 occur in the sign tables.")

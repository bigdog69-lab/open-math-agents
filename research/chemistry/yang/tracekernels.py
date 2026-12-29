"""Reduce products of ordinary and cofactor kernels before expansion.

For a 3 by 3 matrix A, write C for its cofactor matrix and D for det(A).
A^t C = A C^t = D I eliminates one repeated index on either side.
An optional slow route evaluates the original entries directly. All sums
in this module are exact. The input groups represent real, transpose-
symmetrized coefficient functionals, with the two orders already paired.
"""
from collections import defaultdict
from functools import lru_cache
from blockrange import pull as direct
from verify import dec


def reduce_pairs(group, margin, pivot=2):
    layers = defaultdict(lambda: defaultdict(int))

    @lru_cache(None)
    def height(a):
        return min(a[0][pivot], a[1][pivot])

    def store(e, a, b, w):
        if b < a:
            a, b = b, a
        layers[height(a)+height(b)][e, a, b] += w

    for (h, (s, r, left), (v, u, right)), data in group.items():
        assert left == right == margin and set(data)=={0}
        store(h, (s,r), (v,u), data[0])

    @lru_cache(None)
    def up(a, j):
        return tuple(x+int(i==j) for i,x in enumerate(a))

    @lru_cache(None)
    def down(a):
        s, r = a
        return tuple((s[i]*r[i], (dec(s,i),dec(r,i))) for i in range(3) if s[i]*r[i])

    # Expand along a distinguished slot of each kernel. The sum over the
    # three possible common row indices collapses by A^t C = D I.
    # Every replacement has strictly smaller total height.
    for layer in range(max(layers,default=0),0,-1):
        values = layers.pop(layer, {})
        for (e, a, b), weight in values.items():
            if not weight:
                continue
            if not height(a):
                a, b = b, a
            assert height(a) > 0
            s, r = (dec(z,pivot) for z in a)
            for j in range(3):
                if j != pivot:
                    store(e, (up(s,j),up(r,j)), b, -weight)
            for count, c in down(b):
                store(e+1, (s,r), c, count*weight)
        values.clear()
    assert not set(layers)-{0}
    result = {}
    for (e,a,b), w in layers[0].items():
        if w:
            for s,r in (a,b):
                assert tuple(s[i] + sum(r) - r[i] + e for i in range(3)) == margin
            result[e, (*a,margin), (*b,margin)] = {0:w}
    return result


def pull(group, h, m, d, cap):
    assert h == -1 and cap == 1
    compact = reduce_pairs(group, m)
    print(f"  {len(group)} pairs reduced to {len(compact)}", flush=True)
    yield from direct(compact, h, m, d, cap)

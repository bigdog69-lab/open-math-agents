"""Check the selection rules against graph deletions, with exact integers.

Run python3 small.py. No external dependencies. Exhausts all labeled
simple connected graphs with 1 to 6 vertices. This is a regression
test, independent of the proof for arbitrary order.
"""
from functools import lru_cache
from itertools import combinations
from collections import Counter


def initial(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def layers(a):
    """Faddeev-LeVerrier for adj(X I - A) and det(X I - A)."""
    n = len(a)
    js = [initial(n)]
    s = [1]
    for k in range(1, n+1):
        b = [[sum(x*y for x, y in zip(row, col)) for col in js[-1]]
             for row in a]  # every coefficient matrix is symmetric
        c, rem = divmod(-sum(b[i][i] for i in range(n)), k)
        assert rem == 0
        s.append(c)
        for i in range(n):
            b[i][i] += c
        js.append(b)
    assert all(not any(r) for r in js[-1])
    return s[::-1], js[:-1][::-1]


@lru_cache(maxsize=None)
def charpoly(a):
    """Signed permutation expansion by dynamic programming on column sets."""
    n = len(a)
    table = {0: [1]+[0]*n}
    for i in range(n):
        new = {}
        for mask, p in table.items():
            for j in range(n):
                bit = 1 << j
                if mask & bit or (i != j and not a[i][j]):
                    continue
                q = new.setdefault(mask | bit, [0]*(n+1))
                sign = (-1)**(bin(mask >> (j+1)).count('1') + (i != j))
                for k, v in enumerate(p[:i+1]):
                    q[k+(i == j)] += sign*v
        table = new
    return table[(1 << n)-1]


def cut(a, i):
    return tuple(r[:i]+r[i+1:] for r in a[:i]+a[i+1:])


def order(p):
    return next((i for i, x in enumerate(p) if x), 1000)


def product(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                out[i+j] += x*y
    return out


def distances(a):
    d = [[0 if i == j else (1 if v else 99) for j, v in enumerate(row)]
         for i, row in enumerate(a)]
    for j, r in enumerate(d):
        for x in d:
            for k in range(len(x)):
                x[k] = min(x[k], x[j]+r[k])
    return d


def letter(t):
    return 'C' if t == {True} else 'I' if t == {False} else 'X'


def classify(a, dist):
    n = len(a)
    s, js = layers(a)
    assert charpoly(a) == s
    h = order(s)
    p = js[h-1] if h else [[0]*n for _ in a]
    q = js[h] if h < n else [[0]*n for _ in a]
    cuts = [cut(a, i) for i in range(n)]
    char = [charpoly(x) for x in cuts]
    odd, even, self = set(), set(), set()
    for i in range(n):
        assert [b[i][i] for b in js] == char[i]
        rule = bool(p[i][i] or q[i][i])
        assert rule == (order(char[i]) <= h)
        self.add(rule)
    for i, j in combinations(range(n), 2):
        v = charpoly(cut(cuts[j], i))
        adj = [b[i][j] for b in js]
        sq = [x-y for x, y in zip(product(char[i], char[j]), product(s, v))]
        assert product(adj, adj) == sq
        direct = order(adj) == min(h, order(char[i]), order(char[j]), order(v))
        if p[i][i] and p[j][j]:
            rule = p[i][j]**2 == p[i][i]*p[j][j]
        elif p[i][i] or p[j][j]:
            rule = False
        else:
            rule = q[i][j] != 0
        assert direct == rule
        (odd if dist[i][j] % 2 else even).add(rule)
    return ''.join(map(letter, (odd, even, self))), h


def main():
    sizes = [0, 1, 1, 4, 38, 728, 26704]
    for n in range(1, 7):
        results = Counter()
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            a = [[0]*n for _ in range(n)]
            for k, (i, j) in enumerate(pairs):
                a[i][j] = a[j][i] = (mask >> k) & 1
            d = distances(a)
            if 99 in d[0]:
                continue
            code, h = classify(tuple(map(tuple, a)), d)
            results[code, min(h, 2)] += 1
        assert sum(results.values()) == sizes[n]
        for code in [('CIX', 0), ('ICC', 1), ('IXC', 1), ('ICX', 2)]:
            assert not results[code]
        print('n', n, 'connected', sizes[n], 'pairs', sizes[n]*n*(n-1)//2,
              'code/nullity classes', len(results), flush=True)
    print('All checks passed.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    main()

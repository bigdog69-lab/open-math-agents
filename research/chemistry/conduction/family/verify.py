"""Verify CIX directly from a simple undirected edge list on 0..n-1.

Uses breadth-first search and integer determinants. In the nonsingular
case the original polynomial test only needs the constant term. This
program does not use the construction, inverse formula or group symmetry.
"""
from collections import Counter, deque
from hashlib import sha256
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(data):
    edges = set()
    for line in data.decode('ascii').splitlines():
        if not line.strip():
            continue
        a,b = map(int, line.split())
        require(a != b and min(a,b) >= 0, 'invalid edge')
        e = min(a,b), max(a,b)
        require(e not in edges, 'duplicate edge')
        edges.add(e)
    require(edges, 'empty graph')
    n = 1 + max(y for _,y in edges)
    require(n <= 1 + len(edges), 'missing vertices or disconnected graph')
    neighbors = [set() for _ in range(n)]
    for a,b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    return neighbors


def distances(g, a):
    q = deque([a])
    d = {a: 0}
    while q:
        u = q.popleft()
        for v in g[u]:
            if v not in d:
                q.append(v)
                d[v] = d[u] + 1
    require(len(d) == len(g), 'disconnected graph')
    return d


def determinant(a):
    """Fraction-free Bareiss elimination with row swaps. Consumes a."""
    n = len(a)
    if n == 0:
        return 1
    last, sign = 1, 1
    for k in range(n-1):
        t = next((i for i in range(k,n) if a[i][k]), None)
        if t is None:
            return 0
        if t != k:
            a[k],a[t] = a[t],a[k]
            sign = -sign
        x = a[k]
        for i in range(k+1,n):
            y = a[i]
            for j in range(k+1,n):
                num = y[j]*x[k] - x[j]*y[k]
                y[j],rem = divmod(num,last)
                require(rem == 0, 'inexact elimination')
        last = x[k]
    return sign*a[-1][-1]


def check(file, verbose=True):
    data = file.read_bytes()
    g = read(data)
    n = len(g)
    a = [[int(j in ns) for j in range(n)] for ns in g]
    det = determinant([r.copy() for r in a])
    require(det != 0, 'nullity must be zero')
    counts = Counter()
    diameter = 0
    adj = [[0]*n for _ in range(n)]
    for i in range(n):
        d = distances(g,i)
        diameter = max(diameter, max(d.values()))
        for j in range(i,n):
            # adj(A)[i,j] omits row j and column i.
            minor = [r[:i]+r[i+1:] for k,r in enumerate(a) if k != j]
            cofactor = (-1)**(i+j) * determinant(minor)
            adj[i][j] = adj[j][i] = cofactor
            if i == j:
                counts['ipso on' if cofactor else 'ipso off'] += 1
            else:
                odd = d[j] % 2
                require(bool(cofactor) == bool(odd), f'wrong device at {i},{j}')
                counts['odd on' if odd else 'even off'] += 1
    require(len(counts) == 4, 'a required class is missing')
    for i in range(n):
        for j in range(n):
            require(sum(adj[k][j] for k in g[i]) == det*(i == j), 'adjugate product')
    if verbose:
        print(file.name, sha256(data).hexdigest())
        print('vertices', n, 'edges', sum(map(len,g))//2, 'diameter', diameter,
              'determinant', det, 'nullity 0')
        print('CIX verified', dict(sorted(counts.items())))
    return det, adj, counts


if __name__ == '__main__':
    if not sys.argv[1:]:
        raise SystemExit('Usage: python3 verify.py answer.txt [more files]')
    for name in sys.argv[1:]:
        check(Path(name))

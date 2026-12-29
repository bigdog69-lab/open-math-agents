"""Certify a uniform continuous-time chain with integer jump rates.

Only Python's standard library is used. All decisions use exact integers
or fractions. Displayed decimal values are rounded outwards.
"""
import json
import sys
from fractions import Fraction as F
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def generator(rows):
    n = len(rows)
    require(3 <= n <= 31, 'number of states')
    require(all(len(row) == n for row in rows), 'matrix size')
    require(all(type(x) is int and x >= 0 for row in rows for x in row), 'nonnegative integer rates')
    Q = [row[:] for row in rows]
    for i, row in enumerate(rows):
        require(row[i] == 0, 'off-diagonal rates only')
        require(all(bool(x) == bool(rows[j][i]) for j, x in enumerate(row)), 'two-way support')
        Q[i][i] = -sum(row)
    require(all(sum(col) == 0 for col in zip(*Q)), 'uniform stationarity')
    seen = {0}
    for _ in range(n):
        seen.update({j for i in seen for j, k in enumerate(rows[i]) if k})
    require(len(seen) == n, 'connected support')
    return Q


def charpoly(Q):
    # Newton identities from exact traces of Q to the powers 1,...,n.
    n = len(Q)
    V = [[int(i == j) for j in range(n)] for i in range(n)]
    cols = [[(i, x) for i, x in enumerate(col) if x] for col in zip(*Q)]
    C, tr = [1], [n]
    for k in range(1, n+1):
        V = [[sum(row[i]*x for i, x in col) for col in cols] for row in V]
        tr.append(sum(V[i][i] for i in range(n)))
        a, b = divmod(-sum(C[k-j]*tr[j] for j in range(1, k+1)), k)
        require(b == 0, 'Newton identity')
        C.append(a)
    require(C[-1] == 0 and C[-2] != 0, 'simple zero')
    return C


def rouche(C, D, a, b, r):
    # Exact complex coefficients of D^n P((a + ib + w)/D), in ascending order.
    A = [(1, 0)]
    for k, c in enumerate(C[1:], 1):
        B = [(x*a-y*b, x*b+y*a) for x, y in A]+[(0, 0)]
        B[0] = (B[0][0] + c*D**k, B[0][1])
        for i, (x, y) in enumerate(A, 1):
            B[i] = (B[i][0]+x, B[i][1]+y)
        A = B
    other = sum((abs(x)+abs(y))*r**i for i, (x,y) in enumerate(A) if i != 1)
    require(r*max(abs(A[1][0]), abs(A[1][1])) > other, 'inconclusive disc')


def log_bounds(u, v, terms=24):
    require(u >= v > 0, 'logarithm arguments')
    t = F(u-v, u+v)
    lo = 2*sum(t**k/k for k in range(1, 2*terms, 2))
    hi = lo + 2*t**(2*terms+1)/((2*terms+1)*(1-t*t))
    return lo, hi


def entropy(W):
    lo = hi = F(0)
    # Count one orientation of each asymmetric edge.
    for i, row in enumerate(W):
        for j, u in enumerate(row):
            v = W[j][i]
            if u > v:
                l, h = log_bounds(u, v)
                lo += (u-v)*l
                hi += (u-v)*h
    return lo/len(W), hi/len(W)


def interval(x, y, digits=10):
    z = 10**digits
    def show(i):
        return ('-' if i < 0 else '')+str(abs(i)//z)+'.'+str(abs(i)%z).zfill(digits)
    return '[' + show(x*z//1) + ', ' + show(-(-y*z//1)) + ']'


def verify(W, discs):
    Q = generator(W)
    n = len(W)
    C = charpoly(Q)
    D, r = discs['scale'], discs['radius']
    points = discs['centers']
    require(all(type(x) is int and x > 0 for x in [D, r]), 'positive scale and radius')
    require(len(points) == n and all(len(p) == 2 and all(type(x) is int for x in p)
                                    for p in points), 'centers')
    for i, (a,b) in enumerate(points):
        rouche(C, D, a, b, r)
        require(all((a-u)**2+(b-v)**2 > 4*r*r for u,v in points[:i]), 'disjoint discs')
    # Each disc contains one root counted with multiplicity. The polynomial
    # is real, so the second and third discs give a conjugate pair.
    require(points[0] == [0,0], 'zero disc')
    a, b = points[1]
    require(a < -r and b > r and points[2] == [a, -b], 'damped complex pair')
    gap = F(a - max(u for u,v in points[3:]) - 2*r, D) if n > 3 else None
    require(gap is None or gap > 0, 'spectral dominance')
    g0, g1 = F(-a-r,D), F(-a+r,D)
    w0, w1 = F(b-r,D), F(b+r,D)
    require(w0 >= g1, 'coherence')
    s0, s1 = entropy(W)
    lo, hi = s0*g0/(w1*w1), s1*g1/(w0*w0)
    require(hi < 1, 'strict ratio')
    print(f'{n} states, {n} disjoint certified discs, uniform stationary law')
    print('gamma', interval(g0,g1))
    print('omega', interval(w0,w1))
    if gap is not None:
        print('real-part gap at least', gap)
    print('sigma', interval(s0,s1))
    print('R', interval(lo,hi))
    print('PASS')
    return lo, hi


if __name__ == '__main__':
    if len(sys.argv) != 3:
        sys.exit('Usage: python3 verify.py rates28.json discs28.json')
    verify(*(json.loads(Path(path).read_text()) for path in sys.argv[1:]))

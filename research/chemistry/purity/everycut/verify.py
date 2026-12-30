"""Verify simultaneous three-copy bounds for fermionic purity.
Python 3.9 or newer, standard library only. Do not disable assertions.
The accompanying proof derives the transform and the error bound.
"""
import json, math, sys, operator, itertools, gzip
from collections import defaultdict
from math import comb, isqrt, lcm

if not __debug__:
    raise RuntimeError("assertions required")

def sign(p):
    return (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))

def permutations():
    P = list(itertools.permutations(range(3)))
    for r, c in itertools.product(P, repeat=2):
        s = sign(r)*sign(c)
        yield operator.itemgetter(*(3*i+j for i in r for j in c)),s
        yield operator.itemgetter(*(3*j+i for i in r for j in c)),s

ACTIONS = list(permutations())

def representative(D,n):
    # A permuted table receives the product of the row and column signs
    # to the Nth power. A sign-reversing symmetry forces zero.
    best = D
    value = 1
    for f,sgn in ACTIONS:
        u = f(D)
        if u < best:
            best, value = u, sgn if n%2 else 1
        elif u == best and n%2 and value != sgn:
            value = 0
    return best,value

def basic(n,i):
    return representative((n-i,i,0, i,n-i,0, 0,0,n),n)

def constant(n,i=0):
    return basic(n,i)[0]

def orientation(n,i):
    v = basic(n,i)[1]
    assert abs(v) == 1
    return v

def coord(n,t,x,z,u):
    m = n-t
    a, b = m+x-u, m+z-u
    D = (t-x-z+u, b, x, a, u, t-x, z, t-z, m)
    # Crossings between strictly different rows and columns.
    inv = b*(a+z) + x*(a+u+t) + u*z + (t-x)*t
    s = (-1)**((inv+a*b+(x+z)*m) % 2)
    T,orientation = representative(D,n)
    return (T,s*orientation) if orientation else (constant(n),0)

def slots(n,t,k):
    return [x for x in range(t//2+1)
            if x in (0,1,k) or t-x in (0,1,k)]

def layout(n,t,k):
    m = n-t
    group = slots(n,t,k)
    for j in range(m+group[-1]+1):
        block = [x for x in group if j <= m+x and
                 (2*x != t or j%2 == n%2) and (j != m or x != 0)]
        if block:
            yield j, block

def data(B,q,w,j):
    # Descend in intersection size using the Johnson graph recurrence.
    assert 0 <= j <= q <= w <= B//2
    out = [comb(B-q-j,w-q)]
    e = j*(B+1-j)
    for v in range(q,0,-1):
        a = ((q-v)*(w-v)+v*(B-q-w+v)-e)*out[-1]
        if v < q:
            a -= (v+1)*(B-q-w+v+1)*out[-2]
        z, r = divmod(a,(q-v+1)*(w-v+1))
        assert r == 0
        out.append(z)
    out.reverse()
    return out

def transform(B,q,w,S):
    # Entry (j,u) in units of 1/S, rounded towards zero.
    weights = [comb(q,u)*comb(B-q,w-u) for u in range(q+1)]
    den = lcm(*weights)
    scale = [den//v for v in weights]
    for j in range(q+1):
        Z = data(B,q,w,j)
        A = [z*z*h for z,h in zip(Z,scale)]
        total = sum(A)
        assert total > 0 and Z[-1] > 0
        yield [(-1 if z<0 else 1)*isqrt((S*S*v)//total) for z,v in zip(Z,A)]

def positive(W,mu):
    # Sylvester's criterion for symmetric matrices of order at most three.
    a = W[0][0]-mu
    assert 1 <= len(W) <= 3 and a > 0
    if len(W) >= 2:
        d,b = W[1][1]-mu,W[0][1]
        f = a*d-b*b
        assert f > 0
    if len(W) == 3:
        c,e,g = W[0][2],W[1][2],W[2][2]-mu
        assert f*g-d*c*c+2*b*c*e-a*e*e > 0

def expand(n,t,values,mu,k):
    m = n-t
    C = defaultdict(int)
    # At j=m test the Gram matrix on e_x - e_0.
    for j,ix in layout(n,t,k):
        W = [[0]*len(ix) for _ in ix]
        for b,z in enumerate(ix):
            for a in range(b+1):
                x = ix[a]
                h = next(values)
                assert type(h) is int
                W[a][b] = W[b][a] = h
                y = h if x==z else 2*h
                C[x,z,j] += y
                if j==m:
                    C[0,x,j] -= y
                    C[0,z,j] -= y
                    C[0,0,j] += y
        positive(W,mu)
    return C

def totals(n,S,mu,values,k):
    ans = defaultdict(int)
    minpivot = S
    error = 0
    for t in range(n+1):
        m = n-t
        C = expand(n,t,values,mu,k)
        for x,z in itertools.combinations_with_replacement(slots(n,t,k),2):
            q,w = m+x,m+z
            v = [0]*(q+1)
            for j,row in enumerate(transform(n+m,q,w,S)):
                if x==0 and j==m:
                    minpivot = min(minpivot,row[q])
                y = C.pop((x,z,j),0)
                error += (q+1)*abs(y)
                if y:
                    for u,r in enumerate(row):
                        v[u] += r*y
            for u,c in enumerate(v):
                key,sign = coord(n,t,x,z,u)
                ans[key] += sign*c
        assert not C
    assert minpivot > 0
    return ans,error,(S+minpivot-1)//minpivot

def verify(c):
    k,S,mu,eta = [c[key] for key in ('k','scale','margin','stability')]
    assert all(type(i) is int and i>0 for i in (k,S,mu,eta))
    assert k>=2 and eta<S and 16*eta>=S
    n = c['n']
    assert type(n) is int and n >= 2*k
    vec = c['coefficients']
    assert type(vec) is list
    values = iter(vec)
    ans,error,L = totals(n,S,mu,values,k)
    assert list(values)==[]
    # Use V=A-A(Slater), so V_constant=0, V_1=1-f_1,
    # V_k=(-1)^k(f_k-1). Compare to 1-f_k - (eta/S)(1-f_1).
    ans[constant(n,k)] += orientation(n,k)*(-1)**k * S*S
    ans[constant(n,1)] += orientation(n,1)*eta*S
    ans.pop(constant(n))
    residual = sum(abs(x) for x in ans.values()) + error
    bound = 4*(L+1)**3
    assert bound*residual < mu*S
    return (n,k,len(vec),eta,S,L,mu*S//(bound*residual))

if __name__ == '__main__':
    if len(sys.argv)<2:
        raise SystemExit("supply one or more certificate archives")
    seen = set()
    for f in sys.argv[1:]:
        with gzip.open(f,'rt',encoding='ascii') as src:
            records = json.load(src)
        assert type(records) is list and records
        for record in records:
            n,k,N,a,S,L,safety = verify(record)
            assert (n,k) not in seen
            seen.add((n,k))
            print(f'PASS n={n}, k={k}, entries={N}, stability>={a*10**8//S}/10^8, '
                  f'pivot reciprocal<={L}, margin ratio>={safety}',flush=True)

"""Exact certificate checks for fermion wedges. Python 3.10+ and python-flint.
No optimizer, NumPy, cache, or source from the certificate search is required.
Usage: python3 verify.py certs/7-7-24.json
"""
import json
import sys
from functools import cache
from fractions import Fraction as F
from itertools import product, permutations
from math import factorial as fac, comb, lcm, prod
from pathlib import Path
from flint import fmpz_mpoly_ctx, fmpz_mat

ctx = fmpz_mpoly_ctx.get(("x","y","z","w"))
x,y,z,w = ctx.gens()
unit = ctx.constant(1)
A = ((unit,unit,unit),(x,unit,y),(z,unit,w))
def minor(i,j):
    s,t = (r for r in range(3) if r != i)
    a,b = (c for c in range(3) if c != j)
    return (-1)**(i+j)*(A[s][a]*A[t][b]-A[s][b]*A[t][a])
C = tuple(tuple(minor(i,j) for j in range(3)) for i in range(3))
D = sum(A[0][j]*C[0][j] for j in range(3))

def dec(t,j):
    v = list(t)
    v[j] -= 1
    return tuple(v)

@cache
def kernel(dual, left, right):
    """Sum of products over bijections of two ordered lists with these counts."""
    if not any(left):
        assert not any(right)
        return unit
    mat = C if dual else A
    i = next(i for i in range(3) if left[i])
    return sum(n*mat[i][j]*kernel(dual, dec(left,i), dec(right,j))
               for j,n in enumerate(right) if n)

def gram(V, entries, number):
    r = len(V)
    assert r > 0 and all(len(t)==number for t in V)
    assert all(type(v) is int for row in V for v in row)
    assert len(entries) == r*(r+1)//2 and all(type(q) is int for q in entries)
    q = [[0]*r for _ in range(r)]
    it = iter(entries)
    for i in range(r):
        for j in range(i,r):
            q[j][i] = q[i][j] = next(it)
        assert fmpz_mat([row[:i+1] for row in q[:i+1]]).det() > 0
    B = fmpz_mat(V)
    return B.transpose()*fmpz_mat(q)*B

def check_test(h, modes, vectors, values, mu):
    assert type(h) is int and h >= 0 and modes
    counts = []
    for s,t in modes:
        assert len(s)==len(t)==3
        assert all(type(e) is int and e>=0 for e in s+t)
        assert tuple(s[j]+sum(t)-t[j]+h for j in range(3)) == mu
        counts.append((tuple(s),tuple(t)))
    assert len({(sum(s),sum(t)) for s,t in counts})==1
    B = gram(vectors,values,len(counts))
    part = ctx.constant(0)
    for i,(s,t) in enumerate(counts):
        for j,(a,b) in enumerate(counts):
            if B[i,j]:
                part += int(B[i,j]) * (kernel(False,s,a)*kernel(True,t,b))
    return part * D**h

def all_tables(m):
    """All possible exponent tables, by filling the first two rows."""
    def row(total,upper):
        for i in range(min(total,upper[0])+1):
            for j in range(min(total-i,upper[1])+1):
                if total-i-j <= upper[2]:
                    yield (i,j,total-i-j)
    for a in row(m[0],m):
        r = tuple(u-v for u,v in zip(m,a))
        for b in row(m[1],r):
            yield a,b,tuple(u-v for u,v in zip(r,b))

def read_poly(poly,mu):
    # All remaining exponents are fixed by the margins.
    terms = {tuple(map(int,k)):int(v) for k,v in poly.to_dict().items()}
    out = {}
    for t in all_tables(mu):
        k = t[1][0],t[1][2],t[2][0],t[2][2]
        if k in terms:
            out[t] = terms.pop(k)*prod(fac(e) for row in t for e in row)
    assert not terms
    return out

def transpose_cross(t,col,d,m,weights):
    if col == -1:
        return weights.get(t,0)
    # Expand (M_ij - M_ih M_hj)^n with M_hh=1, changing row h's sign.
    rows = [i for i in range(3) if i != col]
    positions = list(product(rows,repeat=2))
    total = 0
    for take in product(*(range(t[i][j]+1) for i,j in positions)):
        T = [list(row) for row in t]
        coeff = (-1)**sum(t[col][j] for j in rows)
        for (i,j),s in zip(positions,take):
            T[i][j] -= s
            T[i][col] += s
            T[col][j] += s
            coeff *= (-1)**s*comb(t[i][j],s)
        T[col][col] = d-m[col]-sum(T[col][j] for j in rows)
        total += coeff*weights.get(tuple(map(tuple,T)),0)
    return total

def action(t):
    """Orbit sum with the two odd exchange signs and real transpose symmetry."""
    for r,c in product(((0,1,2),(1,0,2)),repeat=2):
        u = tuple(tuple(t[i][j] for j in c) for i in r)
        sign = 1 if r==c else -1
        yield sign,u
        yield sign,tuple(zip(*u))

def squash(v):
    result = {}
    for t,o in v.items():
        if o:
            for sign,k in action(t):
                result[k] = result.get(k,0) + sign*o
    return {t:x for t,x in result.items() if x}

def rhs(p,q,d,cert):
    m = p,p,q
    total = lcm(*(row[3] for row in cert))
    polys = {}
    for col,h,num,den,modes,vectors,entries in cert:
        assert col in (-1,0,1,2)
        assert type(num) is int and type(den) is int and min(num,den)>0
        mu = tuple(d-n if j==col else n for j,n in enumerate(m))
        poly = check_test(h,modes,vectors,entries,mu)
        polys[col] = polys.get(col,0) + (total//den*num)*poly
    kernel.cache_clear()
    tables = {col:read_poly(poly,tuple(d-n if j==col else n for j,n in enumerate(m)))
              for col,poly in polys.items()}
    return {t:sum(transpose_cross(t,h,d,m,B) for h,B in tables.items())
            for t in all_tables(m)},total

def yang(p,q,d):
    assert d%2==0 and p%2==1 and q%2==1 and p>0 and q>0 and p+q<=d
    a,b,c = p//2,q//2,(d-p-q)//2
    return F(comb(a+b,a)*comb(c+a,a),comb(a+b+c,a))

def average(t,p,q,y):
    k = t[1][0]
    return (y*int(t[2][2]==q)-int(t[2][0]==0))*F((-1)**k,comb(p,k))

def verify(path):
    p,q,d,cert = json.loads(path.read_text())
    y = yang(p,q,d)
    R,total = rhs(p,q,d,cert)
    G = squash({t:average(t,p,q,y) for t in R})
    R = squash(R)
    assert len(R) and set(R)==set(G)
    t0 = next(iter(G))
    ratio = R[t0]/G[t0]
    assert ratio>0 and all(R[t]==ratio*G[t] for t in G)
    print(f"OK {path.name}: p={p}, q={q}, M={d}, bound={y}, "
          f"{len(cert)} PSD tests, {len(G)} nonzero symmetric entries.",flush=True)
if __name__ == "__main__":
    if not __debug__ or len(sys.argv)<2:
        raise SystemExit("Enable assertions and specify certificate JSON files.")
    for filename in sys.argv[1:]:
        verify(Path(filename))

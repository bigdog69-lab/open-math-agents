"""Exact polynomial identity for a family of ambient dimensions.

Uses full symmetric tensor kernels at two to four parameter values.
See Range.md, Sixteen.md and Eighteen.md for the degree bounds before interpolation.
The independent tests run with Python 3.10+ and python-flint.
"""
import gzip
from decimal import Decimal
from collections import defaultdict
from verify import (Path, sys, json, comb, prod, lcm, fac, fmpz_mat, ctx, D,
                    kernel, all_tables, read_poly, transpose_cross, squash, yang, F)


def factorials(v):
    return prod(fac(e) for e in v)


def positive(grid, low, extras, size):
    assert size > 0 and len(low) == size*(size+1)//2
    assert all(type(x) is int for x in low)
    data = [x*grid for x in low]
    seen = set()
    for i,r in extras:
        assert type(i) is int and 0 <= i < len(low) and i not in seen
        assert type(r) is int and 0 < r < grid
        seen.add(i)
        data[i] += r
    # Q/grid is the sum of the positive definite low-size*I and a
    # strictly diagonally dominant symmetric matrix with positive diagonal.
    A,Q = [[0]*size for _ in range(size)], fmpz_mat(size,size)
    k = 0
    for i in range(size):
        for j in range(i,size):
            A[j][i] = A[i][j] = low[k] - size*int(i==j)
            Q[j,i] = Q[i,j] = data[k]
            k += 1
        assert fmpz_mat([row[:i+1] for row in A[:i+1]]).det() > 0
    return Q


def permutation(h):
    if h == -1:
        return (0,1,2)
    return tuple(i for i in range(3) if i != h)+(h,)


def complement(m,h,d):
    return tuple(d-m[i] if i==h else m[i] for i in permutation(h))


def masks(raw,e,m,h,d):
    out = []
    margins = complement(m,h,d)
    for s,r in raw:
        assert len(s) == len(r) == 3
        assert all(type(z) is int and z>=0 for z in s+r)
        a = tuple(s[i]+sum(r)-r[i]+e for i in range(3))
        if h == -1:
            assert a == margins
        else:
            assert a[2] <= 3 and all(x<=y for x,y in zip(a,margins))
        out.append((tuple(s),tuple(r),a))
    assert len({(sum(s),sum(r)) for s,r,a in out}) == 1
    return out


def poly_grams(tests,grid,common,m,d):
    # Sum Gram matrix polynomials on equal pairs of modes before computing kernels.
    groups = defaultdict(lambda:defaultdict(lambda:defaultdict(int)))
    for h,e,shift,c,raw,rows,low,extras in tests:
        assert type(h) is int and h in (-1,0,2)
        assert all(type(k) is int and k>=0 for k in (e,shift,c)) and c>0
        modes = masks(raw,e,m,h,d)
        Q = positive(grid,low,extras,len(rows))
        power = len(rows[0])
        assert power>0 and all(len(v)==power for v in rows)
        assert all(len(a)==len(raw) and all(type(k) is int for k in a) for v in rows for a in v)
        V = [fmpz_mat([v[k] for v in rows]) for k in range(power)]
        for l in range(2*power-1):
            mat = fmpz_mat(len(raw),len(raw))
            for k in range(power):
                if 0<=l-k<power:
                    mat += V[k].transpose()*Q*V[l-k]
            for i,row in enumerate(mat.tolist()):
                for j,value in enumerate(row):
                    if i <= j and value:
                        assert value == mat[j,i]
                        left,right = sorted([modes[i],modes[j]])
                        groups[h][e,left,right][l+shift] += int(value)*(common//c)*(2 if i!=j else 1)
    return groups


def pull(group,h,m,d,cap):
    # Contract blocks of small integer kernel coefficients with the large
    # Gram weights. A bounded workspace avoids repeated additions of dense
    # polynomials whose individual coefficients have thousands of digits.
    perm = permutation(h)
    margin = complement(m,h,d)
    def residual(a):
        return tuple(x-y for x,y in zip(margin,a))
    tables = list(all_tables(margin))
    def code(t):
        return t[1][0],t[1][2],t[2][0],t[2][2]
    index = {code(t):i for i,t in enumerate(tables)}
    assert len(index)==len(tables)
    degrees = sorted({k for v in group.values() for k in v})
    result = fmpz_mat(len(degrees),len(index))
    items = list(group.items())
    batch = 48
    for lo in range(0,len(items),batch):
        a0 = items[lo:lo+batch]
        B = fmpz_mat(len(degrees),len(a0))
        P = fmpz_mat(len(a0),len(index))
        for j,((e,(s,r,a),(v,u,b)),coeffs) in enumerate(a0):
            base = D**e * kernel(False,s,v) * kernel(True,r,u)
            if h != -1:
                A,R = residual(a),residual(b)
                assert min(A+R)>=0 and sum(A)==sum(R)
                base *= kernel(False,A,R)
                c = factorials(A)*factorials(R)
            else:
                c = 1
            assert cap % c == 0
            for row,k in enumerate(degrees):
                B[row,j] = coeffs.get(k,0)*(cap//c)
            for mon,value in base.terms():
                P[j,index[mon]] = value
        result += B*P
        if lo % 960 == 0:
            kernel.cache_clear()
            print(f"  d={d} processed {lo+len(a0)} of {len(items)}",flush=True)
    kernel.cache_clear()
    ix = tuple(perm.index(i) for i in range(3))
    # Use both orientations of a symmetric Gram matrix. Transposition
    # interchanges the two modes, including in the residual kernel.
    for row,k in enumerate(degrees):
        weights = {}
        for j,t in enumerate(tables):
            v = int(result[row,j])+int(result[row,index[code(tuple(zip(*t)))]])
            assert v%2 == 0
            if v:
                weights[tuple(tuple(t[i][j] for j in ix) for i in ix)] = (v//2)*prod(factorials(r) for r in t)
        yield k,{t:transpose_cross(t,h,d,m,weights) for t in all_tables(m)}


def factors(p,q,d):
    a,b = sorted((p//2,q//2))
    c = (d-p-q)//2
    def multiply(n,first):
        w = [n]
        for i in range(first,first+a):
            w = [i*x+y for x,y in zip(w+[0],[0]+w)]
        return w
    U = multiply(comb(a+b,a),c+1)
    V = multiply(1,b+c+1)
    assert F(U[0],V[0]) == yang(p,q,d)
    return U,V


def check(path):
    with gzip.open(path,'rt',encoding='utf-8') as f:
        # Some entries exceed Python's default decimal digit threshold.
        # Decimal parses integers exactly and keeps this change local.
        obj = json.load(f, parse_int=lambda s: int(Decimal(s)))
    p,q,d = obj['p'],obj['q'],obj['d']
    assert all(type(k) is int for k in (p,q,d)) and d>=2*p+q
    U,V = factors(p,q,d)
    m = p,p,q
    grid,tests,mix = obj['grid'],obj['tests'],obj['mix']
    assert type(grid) is int and grid>0
    common = lcm(*(test[3] for test in tests),*(entry[3] for entry in mix))
    # In a complemented test, a mode's differentiated degree in the
    # last diagonal entry is bounded by its auxiliary last-color count.
    height = max([1]+[s[2]+sum(r)-r[2]+e
                      for h,e,shift,c,raw,*_ in tests if h != -1 for s,r in raw])
    assert height in (1,2,3)
    cap = fac(d+2*height)**6
    scale = fac(height)  # Clear the denominators of Lagrange interpolation.
    total = defaultdict(lambda:defaultdict(int))
    strict = False
    for i,j,shift,c,low,extra in mix:
        assert all(type(k) is int and k>=0 for k in (i,j,shift,c,low,extra))
        assert i in (1,2) and j<=min(m[0],m[i]) and c>0
        w = (low*grid+extra)*(common//c)*cap*scale
        assert w>0
        if j==shift==0:
            strict = True
        z = 3-i
        for t in all_tables(m):
            if t[i][0]==j:
                for k,(a,b) in enumerate(zip(U,V)):
                    total[shift+k][t] += w*(-1)**j*(b*int(t[z][0]==0)-a*int(t[z][z]==m[z]))
    assert strict
    for h in sorted(set(test[0] for test in tests)):
        group = poly_grams([test for test in tests if test[0]==h],grid,common,m,d)[h]
        print(f"Checking color {h} with {len(group)} unordered pairs of modes.",flush=True)
        if h == -1:
            # A direct test has no growing residual power.
            basis = [(scale,)]
        elif height == 1:
            basis = [(1,-1),(0,1)]
        elif height == 2:
            # Twice the Lagrange basis on 0,1,2 in increasing powers.
            basis = [(2,-3,1),(0,4,-2),(0,-1,1)]
        else:
            # Six times the Lagrange basis on 0,1,2,3.
            basis = [(6,-11,6,-1),(0,18,-15,3),(0,-9,12,-3),(0,2,-3,1)]
        for step,poly in enumerate(basis):
            for k,values in pull(group,h,m,d+2*step,cap):
                for t,v in values.items():
                    for j,w in enumerate(poly):
                        if w:
                            total[k+j][t] += w*v
        del group
    for k,vec in sorted(total.items()):
        assert not squash(vec), f"nonzero coefficient at degree {k}"
    print(f"OK {path.name}: p={p}, q={q}, all d={d}+2t for integer t>=0, "
          f"{len(tests)} positive tests, {len(mix)} mixing weights, "
          f"checked coefficients through degree {max(total)}.",flush=True)


if __name__ == "__main__":
    if not __debug__ or len(sys.argv)<2:
        raise SystemExit("Enable assertions and pass compressed certificate files.")
    for name in sys.argv[1:]:
        check(Path(name))

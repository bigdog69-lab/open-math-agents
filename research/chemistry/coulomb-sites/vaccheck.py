"""Exact proof replay for strict convexity of minimum Coulomb costs on six sites.

Use Python 3.10+ with optional python-flint. All decisions use integer arithmetic.
No input from the optimization code or floating-point solver is needed.
"""
import gzip
import json
from pathlib import Path
from math import isqrt
from itertools import combinations
import sys
try:
    from flint import fmpz_mat
except ImportError:
    fmpz_mat = None

if not __debug__:
    raise SystemExit("Enable assertions.")

def pair_vector(a, b, edges, c=1):
    e = (min(a,b), max(a,b))
    assert e in edges
    return tuple(c if t==e else 0 for t in edges)

def diff(v, w):
    return tuple(a-b for a,b in zip(v,w,strict=True))

def negate(v):
    return tuple(-x for x in v)

def add(v,w):
    return diff(v,negate(w))

def initial(m,edges):
    """Rows in weight variables. Flag 1 means strictly positive, 0 nonnegative."""
    assert type(m) is int and m in (0,2)
    def expr(T):
        return tuple(int(i in T and j in T) for i,j in edges)+(int(m in T),)
    s=range(6)
    a,b=(0,1),(2,3,4,5)
    both=add(expr(a),expr(b))
    priced=[]
    # Failure of strict convexity makes every triple cost twice at least
    # the sum of the two optimal costs. These are weak inequalities.
    for Y in combinations(s,3):
        priced.append((diff(add(expr(Y),expr(Y)),both),0))
    for X in [a,b]:
        for Y in combinations(s,len(X)):
            if X!=Y:
                priced.append((diff(expr(Y),expr(X)),0))
    # Each input inequality has last coefficient 0, 1 or -1.
    # Add every pair with opposite coefficients. Keeping only consequences
    # of a feasible system suffices to prove that it is impossible.
    rows={}
    def put(v, strict=0):
        rows[v]=max(rows.get(v,0),strict)
    for u,h in priced:
        assert u[-1] in (-1,0,1)
        if u[-1]==0:
            put(u[:-1],h)
        elif u[-1]==1:
            for v,k in priced:
                if v[-1]==-1:
                    put(add(u[:-1],v[:-1]),max(h,k))
    # Relabel within the two sets while fixing the distinguished vertex.
    def order(i,J):
        for a,b in zip(J,J[1:]):
            put(diff(pair_vector(i,a,edges),pair_vector(i,b,edges)))
    if m==2:
        order(2,[0,1])
        order(2,[3,4,5])
    else:
        order(0,[2,3,4,5])
    return list(rows.items())+[(pair_vector(i,j,edges),1) for i,j in edges]

def relation(M):
    """Suggest a linear relation. The caller verifies it by integer sums."""
    if fmpz_mat is not None:
        K, d = fmpz_mat(M).transpose().nullspace()
        assert d == 1
        return [int(K[i,0]) for i in range(len(M))]
    # Pure Python fraction-free elimination on the transposed system.
    # A minimal relation has every coefficient nonzero. Its first m-1
    # rows are independent, so the last unknown can be left free.
    rows = [list(col) for col in zip(*M) if any(col)]
    m = len(M)
    previous = 1
    for i in range(m-1):
        pivot = next(j for j in range(i,len(rows)) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        p = rows[i]
        c = p[i]
        for j in range(i+1,len(rows)):
            q = rows[j]
            t = q[i]
            for r in range(i+1,m):
                q[r] = (c*q[r] - t*p[r]) // previous
        previous = c
    x = [0]*(m-1) + [previous]
    for i in range(m-2,-1,-1):
        x[i], rem = divmod(-sum(rows[i][j]*x[j] for j in range(i+1,m)), rows[i][i])
        assert rem == 0
    return x

def leaf(rows,ids):
    assert type(ids) is list and all(type(j) is int and 0<=j<len(rows) for j in ids)
    assert ids==sorted(set(ids)) and 0<len(ids)<=len(rows[0][0])+1
    # Elimination only suggests coefficients. Verify every one of the cancellation
    # identities again by direct integer summation.
    M=[rows[j][0] for j in ids]
    a=relation(M)
    if a[0]<0:
        a=negate(a)
    assert min(a)>0
    assert any(rows[j][1] for j in ids)
    assert all(sum(p*q for p,q in zip(a,col))==0 for col in zip(*M))

def geometric(rule,edges):
    size=len(edges)
    if rule[0]==1:
        _,i,j,k,a,b=rule
        assert all(type(x) is int for x in rule)
        assert 0<a<b and len({i,j,k})==3 and 0<=min(i,j,k) and max(i,j,k)<size
        assert len(set(edges[i]+edges[j]+edges[k]))==3
        # If both inequalities failed, d_j + d_k < d_i.
        yield diff(pair_vector(*edges[i],edges,b),pair_vector(*edges[j],edges,a))
        yield diff(pair_vector(*edges[i],edges,b),pair_vector(*edges[k],edges,b-a))
    else:
        assert rule[0]==2
        _,u,r,order=rule
        assert len(u)==6 and len(r)==size and sum(u)==0
        assert all(type(x) is int for x in u+r+order) and min(r)>=0
        d=[u[i]*u[j] for i,j in edges]
        assert all(y>0 for x,y in zip(d,r) if x)
        assert sorted(order)==[j for j in range(size) if d[j]<0]
        D=sum(max(z,0)*v*v for z,v in zip(d,r))
        C=sum(max(-z,0)*v*v for z,v in zip(d,r))
        assert D>0 and C>0
        H=tuple(max(z,0)*v**3 for z,v in zip(d,r))
        p={j:isqrt(D**3*r[j]**2//C) for j in order}
        assert min(p.values())>0 and sum(-d[j]*p[j]**2 for j in order)<=D**3
        assert all(p[j]**2*C<=D**3*r[j]**2 for j in order)
        for j in order:
            yield diff(H,pair_vector(*edges[j],edges,p[j]))

def verify(path):
    m,minimum,data=json.loads(gzip.decompress(path.read_bytes()))
    assert m == 2 and type(minimum) is bool and type(data) is list
    assert path.name=='six-cnd-'+str(m)+'.json.gz'
    edges=list(combinations(range(6),2))
    rows=initial(m,edges)
    seq=iter(data)
    tally=[0,0,0]
    def visit():
        rule=next(seq)
        assert type(rule) is list and type(rule[0]) is int and rule[0] in (0,1,2)
        tally[rule[0]]+=1
        if rule[0]==0:
            assert len(rule)==2
            leaf(rows,rule[1])
            return
        alternatives=list(geometric(rule,edges))
        assert alternatives
        start=len(rows)
        for j,cut in enumerate(alternatives):
            pos=len(rows)
            rows.append((cut,0))
            if minimum and rule[0]==2:
                # Select the smallest r_i w_i among the cross pairs.
                # The bound for this particular minimizer follows before
                # truncation. The individual square comparisons preserve it.
                _,u,r,order=rule
                e=order[j]
                for i in order:
                    if i!=e:
                        rows.append((diff(pair_vector(*edges[i],edges,r[i]),
                                          pair_vector(*edges[e],edges,r[e])),0))
            visit()
            del rows[pos:]
            if not minimum:
                rows.append((negate(cut),1))
        del rows[start:]
    visit()
    assert next(seq,False) is False and len(data)==sum(tally)
    print('PASS',path.name,'leaves',tally[0],'triangle splits',tally[1],'squared distance splits',tally[2],flush=True)
    return m
if __name__=='__main__':
    print("Kernel via", "pure Python" if fmpz_mat is None else "python-flint")
    assert len(sys.argv)==2
    verify(Path(sys.argv[1]))

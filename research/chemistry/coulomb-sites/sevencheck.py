"""Exact integer verification for the only seven-site configuration left by exchange.
Python >= 3.10. No packages required. Optional python-flint speeds up relation discovery.
"""
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
from collections import Counter
import sys, json, gzip
from vaccheck import relation, fmpz_mat

if not __debug__:
    raise SystemExit("Run without -O, with assertions on.")

ED = list(combinations(range(7), 2))
G = 192
red = (0, 1, 6)
other = (2, 3, 4, 5)

def index(i, j):
    return ED.index(tuple(sorted((i, j))))

def unit(k):
    return tuple(int(j == k) for j in range(42))

W = [unit(j) for j in range(21)]
def weight(i, j):
    return W[index(i, j)]

def row(*terms):
    # terms are (integer coefficient, row)
    return tuple(sum(k * r[j] for k, r in terms) for j in range(42))

def cost(vertices):
    return row(*[(1, weight(i,j)) for i,j in combinations(vertices,2)])

def cases():
    # Label sites 2,...,5 by a nearest red site. Relabel so these labels
    # are nondecreasing. At most two labels can be 6.
    fore = [index(0,6), index(1,6)]
    for n0 in range(4,-1,-1):
        for n1 in range(4-n0,-1,-1):
            if n0+n1 < 2:
                continue
            labels = (0,)*n0 + (1,)*n1 + (6,)*(4-n0-n1)
            # Choose 0 and 1 so w06 >= w16. Insert w01 anywhere.
            for pos in (2,1,0):
                order = fore[:]
                order.insert(pos,index(0,1))
                yield labels,order

def contradiction(rows,k,indices):
    assert type(indices) is list and all(type(i) is int and 0<=i<len(rows) for i in indices)
    assert 1<=len(indices)<=42 and indices==sorted(set(indices))
    selected = [rows[i] for i in indices]
    # Remove only the column representing lambda. Its coefficient must be negative.
    M = [r[:k]+r[k+1:] for r in selected]
    v = relation(M)
    if v[0]<0:
        v = [-x for x in v]
    assert min(v)>0 and len(v)==len(selected)
    # Check the result anew. No reliance on the algorithm that found v.
    total = row(*zip(v,selected))
    assert total[k]<0 and all(c==0 for j,c in enumerate(total) if j!=k)

def start(labels,order):
    k = order[-1]
    # lambda is the smallest of the three weights inside A.
    # t_e = lambda^3 / w_e^2. In particular t_k=lambda.
    T = [unit(i+21) if i!=k else W[k] for i in range(21)]
    S = W[k]
    def sq(i,j):
        return T[index(i,j)]
    A, B = cost(red), cost((*other,6))
    twice = row((1,B),(-1,A))
    rows = []
    def add(*terms):
        rows.append(row(*terms))
    for J in combinations(range(7),4):
        add((2,cost(J)),(-1,A),(-1,B))
    for n,ref in [(3,A),(5,B)]:
        for J in combinations(range(7),n):
            v = cost(J)
            if v!=ref:
                add((1,v),(-1,ref))
    for j in range(2):
        add((1,W[order[j]]),(-1,W[order[j+1]]))
    # second smallest weight is at most twice the smallest by the triangle inequality
    add((2,S),(-1,W[order[1]]))
    for i in other:
        for a in red:
            add((3,weight(i,a)),(-2,S))
    for i,j in combinations(other,2):
        add((3,weight(i,j)),(-1,S))
    for i,a in zip(other,labels):
        m = weight(i,a)
        add((6,m),(-1,twice))
        for b in red:
            if b==a:
                continue
            r, u = weight(i,b), weight(a,b)
            add((1,m),(-1,r))
            add((2,u),(-1,r))
            add((5,r),(-2,u))
            add((3,m),(-2,u))
    for a in red:
        group = [i for i,t in zip(other,labels) if t==a]
        for i,j in zip(group,group[1:]):
            add((1,weight(i,a)),(-1,weight(j,a)))
        for n in range(2,len(group)+1):
            q = comb(n,2)
            c = isqrt(q**3 * 10000**2 // n**2)
            assert c*c*n*n <= q**3 * 10000**2
            for J in combinations(group,n):
                add((10000,cost(J)),(-c,weight(a,J[-1])))
    # Interval endpoints for the ratios w_e/lambda in units of 1/G.
    # Upper endpoint zero encodes infinity.
    low, high = [G//3]*21, [0]*21
    for i in other:
        for a in red:
            low[index(i,a)] = 2*G//3
    for j in order:
        low[j] = G
    high[order[1]], high[k] = 2*G, G
    for i,a in zip(other,labels):
        low[index(i,a)] = 2*G
        for b in red:
            if b!=a:
                high[index(i,b)] = 2*high[index(a,b)]
    def tangent(i,a):
        # tangent lower bound on 1/x^2 at a/G
        assert type(i) is int and 0<=i<21 and type(a) is int and a>0
        add((a**3,T[i]),(2*G**3,W[i]),(-3*a*G**2,S))
    def interval(i,l,u):
        assert l>0 and (u==0 or u>=l)
        add((G,W[i]),(-l,S))
        if u:
            add((u,S),(-G,W[i]))
            # chord upper bound and constant lower bound on 1/x^2
            add(((l*l+l*u+u*u)*G**2,S),(-(l+u)*G**3,W[i]),(-(l*u)**2,T[i]))
            add((u**2,T[i]),(-G**2,S))
        else:
            add((1,T[i]))
        add((G**2,S),(-l**2,T[i]))
    for i in range(21):
        if i!=k:
            interval(i,low[i],high[i])
            tangent(i,low[i])
    # Squared triangle inequalities. One ordering per third point reproduces
    # the stored row enumeration, including the ordering condition below.
    for e,(i,j) in enumerate(ED):
        for a in range(7):
            if a!=i and a!=j and index(i,a)<index(j,a):
                add((2,sq(i,a)),(2,sq(j,a)),(-1,T[e]))
    for i,a in zip(other,labels):
        for b in red:
            if b!=a:
                add((1,sq(i,b)),(-1,sq(i,a)))
    add((1,T[order[1]]),(-1,T[order[0]]))
    for j,a in enumerate(labels[:-1]):
        if labels[j+1]==a:
            add((1,sq(other[j+1],a)),(-1,sq(other[j],a)))
    for a,b in combinations(red,2):
        for i,j in combinations(other,2):
            # zero-sum vector with entries +1 on a,b and -1 on i,j
            add((1,sq(i,a)),(1,sq(i,b)),(1,sq(j,a)),(1,sq(j,b)),
                (-1,sq(a,b)),(-1,sq(i,j)))
    def cnd(v):
        assert len(v)==7 and all(type(x) is int for x in v) and sum(v)==0
        add(*[(-v[i]*v[j],T[e]) for e,(i,j) in enumerate(ED)])
    return k, rows, low, high, tangent, interval, cnd

def check(j,case,path):
    data = json.loads(gzip.decompress(path.read_bytes()))
    case_id, width, tree = data
    assert type(case_id) is int and j==case_id
    k,rows,lo,hi,tangent,interval,cnd = start(*case)
    assert type(width) is int and len(rows)==width
    counts=Counter()
    def visit(node,low,high):
        n=len(rows)
        ops,rule=node
        assert type(ops) is list and type(rule) is list and type(rule[0]) is int
        for op in ops:
            assert type(op) is list
            if len(op)==2:
                tangent(*op)
                counts['tangents']+=1
            else:
                cnd(op)
                counts['geometry']+=1
        if rule[0]==0:
            assert len(rule)==2
            contradiction(rows,k,rule[1])
            counts['leaves']+=1
        else:
            mode,i,z,left,right=rule
            assert mode==1 and type(i) is int and 0<=i<21
            assert type(z) is int and low[i]<z and (high[i]==0 or z<high[i])
            counts['splits']+=1
            keep=len(rows)
            for tree,side in [(left,0),(right,1)]:
                l,u=low[:],high[:]
                if side==0:
                    u[i]=z
                else:
                    l[i]=z
                interval(i,l[i],u[i])
                tangent(i,z)
                visit(tree,l,u)
                del rows[keep:]
        del rows[n:]
    visit(tree,lo,hi)
    assert counts['leaves']==counts['splits']+1
    print('PASS',path.name,dict(sorted(counts.items())),flush=True)
    return counts

if __name__=='__main__':
    print('Kernel via','pure Python' if fmpz_mat is None else 'python-flint')
    assert len(sys.argv)<=2
    folder=Path(sys.argv[1]) if len(sys.argv)>1 else Path('seven')
    totals=Counter()
    variants=list(cases())
    assert len(variants)==36
    for j,case in enumerate(variants):
        totals.update(check(j,case,folder/f'{j:02d}.json.gz'))
    print('PASS all 36 cases',dict(sorted(totals.items())))

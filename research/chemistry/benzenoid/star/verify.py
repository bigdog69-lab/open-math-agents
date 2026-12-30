"""Independent check of the 7 by 7 magnetic determinant inequality.
Uses integer arithmetic only, with no symbolic or optimization packages.
"""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
from math import prod
import json

def matrix():
    # Labels are (signed coefficient, radial degree, variable number,
    # phase number with an orientation sign). A zero label means absent.
    B = [[[] for _ in range(7)] for _ in range(7)]
    for i, j in enumerate([12,10,10,11,11,12]):
        B[i][i] = [(1,0,0,0),(1,1,0,0),(1,1,i+1,0),(1,1,j,0)]
        B[i][6] = B[6][i] = [(1,1,0,0)]
    B[6][6] = [(1,0,0,0),(3,1,0,0)]
    for i, j in enumerate([7,10,8,11,9,12]):
        f = [(1,1,j,i+1)] if i%2 else [(1,1,0,0),(-1,1,j,i+1)]
        B[i][(i+1)%6] = f
        B[(i+1)%6][i] = [(a,d,k,-w) for a,d,k,w in f]
    return B

def opposite(w):
    return tuple(-j for j in w)

def collect():
    B = matrix()
    full = Counter()
    size = 0
    for p in permutations(range(7)):
        sign = (-1)**sum(a>b for j,a in enumerate(p) for b in p[j+1:])
        for choices in product(*(B[i][p[i]] for i in range(7))):
            size += 1
            coeff,d,m,h = zip(*choices)
            w = tuple(h.count(j)-h.count(-j) for j in range(1,7))
            if any(w):
                full[sum(d),tuple(sorted(j for j in m if j)),w] += sign*prod(coeff)
    raw = Counter()
    for (d,m,w),a in full.items():
        assert full[d,m,opposite(w)] == a
        if a and w > opposite(w):
            raw[d,m,w] += a
    # Substitute v[2j+1] v[2j+2] = v[13+j] + v[7+j]^2.
    for j in range(3):
        new = Counter()
        for (d,m,w),a in raw.items():
            x,y = 2*j+1,2*j+2
            if x in m and y in m:
                assert m.count(x) == m.count(y) == 1
                s = tuple(i for i in m if i not in (x,y))
                for f in [(13+j,), (7+j,7+j)]:
                    new[d,tuple(sorted(s+f)),w] += a
            else:
                new[d,m,w] += a
        raw = new
    raw = {k:v for k,v in raw.items() if v}
    print('Leibniz summands',size,'paired terms after substitution',len(raw))
    print('Nonzero terms by degree',sorted(Counter(d for d,m,w in raw).items()))
    print('Numbers of negative weights by degree',sorted(Counter(d for (d,m,w),a in raw.items() if a<0).items()))
    return raw

def unbounded(m):
    return tuple(x for x in m if not 7<=x<=12)

def ledger():
    # Use x[j]=2 v[j] at j=7,8,9, x[j]=v[j] otherwise.
    # Multiply each cosine weight by 24. At degree seven with no
    # unbounded factors, interpolate in x[10] between zero and one.
    data = Counter()
    for (d,m,w),a in collect().items():
        assert len(m)==len(set(m))
        a *= 24 >> sum(7<=j<=9 for j in m)
        if d==7 and not unbounded(m):
            rest = tuple(j for j in m if j!=10)
            if 10 not in m:
                data[d,0,rest,w] += a
            data[d,8,rest,w] += a
        else:
            data[d,0,m,w] += a
    return data

def check():
    assert __debug__, 'Run without -O'
    cert = json.loads(Path(__file__).with_name('payments.json').read_text())
    assert cert['multiplier']==3 and cert['mask']==8
    rows = ledger()
    support = set(rows)
    count = Counter()
    for d,e,c,m,w,path in cert['patches']:
        m,w = tuple(m),tuple(w)
        r = len(path)
        assert type(c) is int and c>0 and r in (2,3)
        assert (d,e,m,w) in support
        count[r] += 1
        assert all(len(v)==6 and all(type(a) is int for a in v) for _,v in path)
        assert tuple(sum(v[j] for _,v in path) for j in range(6))==w
        rows[d,e,m,w] += c
        for sub,v in path:
            sub,v = tuple(sub),tuple(v)
            key = (d,e,sub,max(v,opposite(v)))
            assert key in support
            assert set(sub)<=set(m) and unbounded(sub)==unbounded(m)
            rows[key] -= r*c
    assert all(a>=0 for a in rows.values())
    print('Two-part and three-part estimates',count[2],count[3])
    print('Final weights',len(rows),'positive',sum(v>0 for v in rows.values()),'minimum',min(rows.values()))
    print('PASS all coefficients of the difference for every admissible choice')

if __name__ == '__main__':
    check()

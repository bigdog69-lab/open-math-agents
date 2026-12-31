"""Check the additional adjacent signed inequalities without a solver."""
from pathlib import Path
from math import comb
import json
def check(k, data):
    a = k+1
    assert len(data) == 1+k*(k-1)//2
    assert all(type(x) is list and len(x)<=1 and all(type(y) is int for y in x) for x in data)
    D = sum(data[0])
    assert D>0
    seq = range(k+1)
    L = [[0]*(k+1) for _ in seq]
    j = 1
    for b in seq:
        for c in range(1,b):
            L[c][b] = sum(data[j])
            L[b][c] = -L[c][b]
            j += 1
    assert j == len(data)
    # Evaluate all rows via the coefficient convolution. Small integer tables only.
    for c in seq:
        V = []
        for i in seq:
            v = [0]*(k+1)
            for p in range(i+1):
                t = (-1)**p * comb(i,p) * comb(a-c+i,p)
                for b in range(k-i+1):
                    v[b+p] += t*comb(k-i,b)
            V.append(v)
        if c>0:
            L[c][0] = D*(c==k) - sum(x*y for x,y in zip(L[c],V[c]))
            L[0][c] = -L[c][0]
        else:
            first = V
            continue
        for i in seq:
            s = sum(x*y for x,y in zip(L[c],V[i])) - D*(c==k==i)
            assert s>=0 and (c!=i or s==0)
    assert all(L[c][b]==-L[b][c] for c in seq for b in seq)
    for i in seq:
        s = D + sum(x*y for x,y in zip(L[0],first[i]))
        assert s>=0 and (i or not s)
    print('PASS',k,a,'square',(k+1)**2)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for k in range(21,30):
        p = Path(__file__).resolve().parent/(f'p{k}-{k+1}.json' if k<29 else 's29-30-1000.json')
        check(k,json.loads(p.read_text()))

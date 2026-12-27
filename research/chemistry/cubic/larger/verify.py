"""Independent BFS verification. Run with Python 3 in this directory."""
from collections import Counter
from pathlib import Path
from itertools import combinations

W = {46:3453, 48:3813, 52:4628, 54:5068, 56:5527, 64:7592,
     66:8159, 68:8743, 72:9998, 74:10640, 76:11315}

def distances(g,x):
    d={x:0}
    order=[x]
    for y in order:
        for z in g[y]:
            if z not in d:
                d[z]=d[y]+1
                order.append(z)
    assert len(d)==len(g)
    return d

def check(n,w):
    g=[list(map(int,s.split())) for s in Path(f'w{n}.txt').read_text().splitlines()]
    assert len(g)==n
    for v,neighbors in enumerate(g):
        assert len(neighbors)==len(set(neighbors))==3 and v not in neighbors
        assert all(0<=x<n and v in g[x] for x in neighbors)
    D=[distances(g,i) for i in range(n)]
    hist=Counter(D[i][j] for i,j in combinations(range(n),2))
    assert sum(hist.values())==n*(n-1)//2
    assert max(hist)<=6 and sum(d*c for d,c in hist.items())==w
    # Lower bounds for hypothetical competitors of larger diameter.
    lower7 = n*(5*n-83)//2+8
    lower8 = max(n*(5*n-83)//2+36, (4*n*n-34*n+44)//2)
    assert w<lower8
    if n in (64,66,68):
        assert w<=lower7
    # Read back the decimal terms in NextOrders.lean as well.
    block=Path('NextOrders.lean').read_text().split(f'lemma witness{n} :',1)[1]
    data=block.split(f'exact table 6 {2*w}',1)[1].split('(by decide +kernel)',1)[0]
    import re
    digits=''.join(re.findall(r'\d{6}', re.sub(r'\* 1_000_000\^\d+','',data)))
    assert digits==''.join(f'{z:02}' for row in g for z in sorted(row))
    return [n,w,max(hist),*(hist[i] for i in range(1,7)),lower7,lower8]

if __name__=='__main__':
    print('n,W,diameter,pairs1,pairs2,pairs3,pairs4,pairs5,pairs6,lower7,lower8')
    for n,w in W.items():
        print(*check(n,w),sep=',')


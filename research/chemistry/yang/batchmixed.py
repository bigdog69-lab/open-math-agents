"""Exact alternative for mixed.py to keep coefficient sizes small.

The same identities are evaluated via blocked matrix multiplication.
Commands from this directory:
    python3 batchmixed.py linked/15-7-30.json.gz
Use Python 3.10 or later with python-flint and assertions enabled.
"""
from collections import defaultdict
import gzip
from decimal import Decimal
from verify import (gram, all_tables, transpose_cross, squash, yang,
                    comb, prod, lcm, json, F, Path, sys)
from blockrange import pull


def replay(path):
    with gzip.open(path,'rt',encoding='utf-8') as f:
        cert = json.load(f,parse_int=lambda s: int(Decimal(s)))
    p,q,d = cert['p'],cert['q'],cert['d']
    assert all(type(k) is int for k in (p,q,d))
    y = yang(p,q,d)
    deg = p,p,q
    edges = cert['tests']
    total = lcm(*(t[3] for t in edges))
    groups = defaultdict(lambda:defaultdict(int))
    for col,h,num,den,modes,V,values in edges:
        assert type(col) is int and col in (-1,0,1,2)
        assert all(type(k) is int and k>0 for k in (num,den))
        assert type(h) is int and h>=0 and modes
        margin = tuple(d-r if i==col else r for i,r in enumerate(deg))
        T = []
        for s,r in modes:
            assert len(s)==len(r)==3 and all(type(z) is int and z>=0 for z in s+r)
            assert tuple(s[i]+sum(r)-r[i]+h for i in range(3)) == margin
            T.append((tuple(s),tuple(r),margin))
        assert len({(sum(s),sum(r)) for s,r,_ in T})==1
        B = gram(V,values,len(T))
        for i,left in enumerate(T):
            for j in range(i,len(T)):
                if B[i,j]:
                    assert B[i,j] == B[j,i]
                    u,v = sorted([left,T[j]])
                    groups[col][h,u,v] += int(B[i,j])*(total//den)*num*(1 if i==j else 2)
    # The tables for each channel are formed before transporting them back.
    # Use the direct kernel with the full margins for that channel.
    trans = {}
    for col,block in groups.items():
        print("Channel",col,"pairs",len(block),flush=True)
        margin = tuple(d-r if i==col else r for i,r in enumerate(deg))
        [(k,res)] = pull({t:{0:w} for t,w in block.items()},-1,margin,d,1)
        assert k==0
        trans[col]=res
    weights = defaultdict(F)
    for i,k,a,b in cert['mix']:
        assert type(i) is int and i in (1,2)
        assert type(k) is int and 0<=k<=p
        assert type(a) is int and type(b) is int and min(a,b)>0
        weights[i,k] += F(a,b)
    nweights = len(weights)
    assert weights[1,0]+weights[2,0]>0
    for a,w in cert['degrees']:
        assert type(w) is int and len(a)==4
        assert all(type(k) is int and k>=0 for k in a)
        assert sum(a)<2*p+q-d
    def check(t):
        result = F(sum(transpose_cross(t,col,d,deg,W) for col,W in trans.items()),total)
        for i in (1,2):
            k,j = t[i][0],3-i
            result += weights[i,k]*(-1)**k*(int(t[j][0]==0)-y*int(t[j][j]==deg[j]))
        for a,w in cert['degrees']:
            result += w*prod(comb(n,k) for n,k in zip(t[0][:2]+t[1][:2],a))
        return result
    R = {t:check(t) for t in all_tables(deg)}
    assert not squash(R)
    print(f"OK {path.name}: p={p}, q={q}, M={d}, bound={y}, "
          f"{len(edges)} PSD tests, {nweights} mixed terms, "
          f"{len(cert['degrees'])} vanishing coefficients.",flush=True)


if __name__=="__main__":
    if not __debug__ or len(sys.argv)<2:
        raise SystemExit("Enable assertions and supply one or more .json.gz files.")
    for file in sys.argv[1:]:
        replay(Path(file))

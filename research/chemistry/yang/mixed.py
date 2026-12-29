"""Exact positive combinations of the two sets of mixing equations.
Each certificate contains a separate parameter triple, ordinary Fischer
tests, weights for the two mixes, and vanishing degree terms.
"""
import gzip
from verify import F, Path, sys, json, comb, prod, rhs, yang, squash


def verify_mixed(path):
    opener = gzip.open if path.suffix == '.gz' else open
    with opener(path,'rt',encoding='utf-8') as f:
        data = json.load(f)
    p,q,d = data['p'],data['q'],data['d']
    assert all(type(n) is int for n in (p,q,d))
    y = yang(p,q,d)
    R,total = rhs(p,q,d,data['tests'])
    signs = {}
    for i,k,num,den in data['mix']:
        assert i in (1,2) and type(k) is int and 0 <= k <= p
        assert type(num) is int and type(den) is int and min(num,den)>0
        signs[i,k] = signs.get((i,k),0) + F(num,den)
    assert signs.get((1,0),0)+signs.get((2,0),0) > 0
    for a,w in data['degrees']:
        assert len(a)==4 and all(type(e) is int and e>=0 for e in a)
        assert sum(a)<2*p+q-d and type(w) is int
    mu = p,p,q
    def relation(t):
        result = F(R[t],total)
        for i in (1,2):
            k,j = t[i][0],3-i
            result += signs.get((i,k),0)*(-1)**k*(int(t[j][0]==0)-y*int(t[j][j]==mu[j]))
        counts = t[0][0],t[0][1],t[1][0],t[1][1]
        for a,w in data['degrees']:
            result += w*prod(comb(n,k) for n,k in zip(counts,a))
        return result
    assert not squash({t:relation(t) for t in R})
    print(f"OK {path.name}: p={p}, q={q}, M={d}, bound={y}, "
          f"{len(data['tests'])} PSD tests, {len(signs)} mixed terms, "
          f"{len(data['degrees'])} vanishing coefficients.",flush=True)


if __name__ == "__main__":
    if not __debug__ or len(sys.argv)<2:
        raise SystemExit("Enable assertions and specify certificate JSON files.")
    for filename in sys.argv[1:]:
        verify_mixed(Path(filename))

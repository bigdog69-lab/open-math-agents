"""Check exact Yang certificates with two contraction spectra.

Use Python 3.10 or later with python-flint, keeping assertions enabled.
    python3 sector36.py --all
Or pass one or more named certificates to check just those cases.
"""
from collections import defaultdict
import gzip
from decimal import Decimal
from verify import (gram, all_tables, transpose_cross, squash, yang,
                    comb, prod, lcm, json, F, Path, sys)
if '--direct' in sys.argv:
    sys.argv.remove('--direct')
    from blockrange import pull
else:
    from tracekernels import pull


def expand(cert, p, q, d):
    """A positive combination of spectral masses, expanded in ordinary moments."""
    weights = defaultdict(F)
    for i,k,a,b in cert['mix']:
        assert type(i) is int and i in (1,2)
        assert type(k) is int and 0<=k<=p
        assert type(a) is int and type(b) is int and min(a,b)>0
        weights[i,k] += F(a,b)
    strong = weights[1,0]+weights[2,0] > 0
    for i,j,c,a,b in cert['ladder']:
        assert all(type(t) is int for t in [i,j,c,a,b])
        assert i in (1,2) and c in (0,1) and min(a,b)>0
        n = p if i==1 else q
        m = n if not c else d-n
        assert d-p-m >= 0 and 0<=j<=min(p,m)
    for i,n in [(1,p),(2,q)]:
        for c,m in [(0,n),(1,d-n)]:
            rows = [(j,F(a,b)) for t,j,h,a,b in cert['ladder'] if (t,h)==(i,c)]
            if not rows:
                continue
            e = d-p-m
            last = min(p,m)
            strong |= set(j for j,_ in rows) == set(range(last+1))
            for k in range(p+1):
                moments = [F(int(k==s)) for s in range(p+1)]
                if c:
                    moments = [F((-1)**k*comb(p-k,s-k) if s>=k else 0) for s in range(p+1)]
                mass = {}
                for j in reversed(range(last+1)):
                    v = moments[j] - sum(comb(t,j)*comb(e+t+j,j)*w for t,w in mass.items())
                    mass[j] = v / comb(e+2*j,j)
                weights[i,k] += sum(w*mass[j] for j,w in rows)
    assert strong
    return weights


def replay(path):
    with gzip.open(path,'rt',encoding='utf-8') as f:
        cert = json.load(f,parse_int=lambda s: int(Decimal(s)))
    p,q,d = cert['p'],cert['q'],cert['d']
    assert all(type(k) is int for k in (p,q,d))
    y = yang(p,q,d)
    deg = p,p,q
    assert p%2==q%2==1 and 7<=p<=q and d==36 and p+q in (30,32)
    assert path.name==f'{p}-{q}-{d}.json.gz'
    weights = expand(cert,p,q,d)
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
    nweights = len(cert['ladder'])
    for a,w in cert['degrees']:
        assert type(w) is int and len(a)==4
        assert all(type(k) is int and k>=0 for k in a)
        assert sum(a)<2*p+q-d
    compare = defaultdict(F)
    for tag, a, b in cert.get("compare", []):
        # W is used only in the self-comparison q=2p-1. The positive
        # extremal value cancels there. The other two dependencies are
        # checked for cycles when running the complete table.
        if tag == 'W':
            assert q == 2*p-1
        elif tag == 'V':
            assert q > 2*p-1
        else:
            assert tag == 'Z'
        assert type(a) is int and type(b) is int and min(a,b)>0
        compare[tag] += F(a,b)
    def check(t):
        result = F(sum(transpose_cross(t,col,d,deg,W) for col,W in trans.items()),total)
        for i in (1,2):
            k,j = t[i][0],3-i
            result += weights[i,k]*(-1)**k*(int(t[j][0]==0)-y*int(t[j][j]==deg[j]))
        for a,w in cert['degrees']:
            result += w*prod(comb(n,k) for n,k in zip(t[0][:2]+t[1][:2],a))
        if compare:
            k = t[1][0]
            V = (p-k)*int(t[2][2]==q)
            T = int(t[2][0]==p-1 and t[1][1]==p)
            H = int(t[2][0]==p-1 and t[1][0]==0)
            Z = int(t[0][0]==1 and t[0][1]==t[1][0]==0)
            W = (p-k)*int(t[2][0]==0)
            result += compare.get('V',0)*(yang(2*p-1,q-p+1,d)*V-H)
            result += compare.get('W',0)*(yang(2*p-1,q-p+1,d)*W-y*H)
            result += compare.get('Z',0)*(yang(p,q-p+1,d)*T-Z)
        return result
    # If an entire x is contracted against y, stationarity forces the coefficient to vanish.
    R = {t:check(t) for t in all_tables(deg)
         if p not in (t[0][2],t[1][2],t[2][0],t[2][1])}
    assert not squash(R)
    print(f"OK {path.name}: p={p}, q={q}, M={d}, bound={y}, "
          f"{len(edges)} PSD tests, {nweights} spectral terms, {len(compare)} comparisons, "
          f"{len(cert['degrees'])} vanishing coefficients.",flush=True)
    return (p,q), sorted(compare)


if __name__=="__main__":
    if not __debug__ or len(sys.argv)<2:
        raise SystemExit("Enable assertions and supply one or more .json.gz files.")
    complete = '--all' in sys.argv
    if complete:
        sys.argv.remove('--all')
        if len(sys.argv)==1:
            sys.argv.extend(Path(__file__).parent/'sector'/f'{p}-{n-p}-36.json.gz'
                            for p in range(7,16,2) for n in (30,32))
    certificates = {}
    for file in sys.argv[1:]:
        pair,tags = replay(Path(file))
        assert pair not in certificates
        certificates[pair] = tags
    if complete:
        required = {(p,n-p) for n in (30,32)
                    for p in range(7,n//2+1,2)}
        assert set(certificates) == required
        established = set()
        while established != required:
            previous = len(established)
            for (p,q),tags in sorted(certificates.items()):
                if (p,q) in established:
                    continue
                needs = []
                for tag in tags:
                    if tag == 'W':
                        assert q == 2*p-1
                        continue
                    a,b = sorted((2*p-1 if tag == 'V' else p, q-p+1))
                    assert a%2 == b%2 == 1 and 0 < a <= b and a+b <= 32
                    # Published results for cuts <= 5 or totals <= 28.
                    if a > 5 and a+b > 28:
                        needs.append((a,b))
                if all(x in established for x in needs):
                    print("established", (p,q), "using", needs, flush=True)
                    established.add((p,q))
            assert len(established) > previous
        print("OK  all", len(established), "cases and comparison order")

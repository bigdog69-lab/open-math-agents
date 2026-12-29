"""Look for a free Klein four action on pentagons and check the seven costs.
Run in a directory with the planar code data or supply its path.
"""
from pathlib import Path
from hashlib import sha256
from itertools import combinations
from collections import Counter
import sys

base=Path(__file__).resolve().parent.parent
if not (base/'analyze.py').exists():
    base=Path(__file__).resolve().parent
sys.path.insert(0,str(base))
from analyze import parse,dual,profile

def automorphisms(g):
    # A directed edge and a global orientation determine the full map.
    for j,neighbors in enumerate(g):
        for l in neighbors:
            for sign in (1,-1):
                perm={0:j,g[0][0]:l}
                todo=[(0,g[0][0])]
                ok=True
                for a,b in todo:
                    c,d=perm[a],perm[b]
                    k=g[c].index(d)-sign*g[a].index(b)
                    for i,e in enumerate(g[a]):
                        w=g[c][(i*sign+k)%3]
                        if e in perm:
                            if perm[e]!=w:
                                ok=False
                                break
                        else:
                            perm[e]=w
                            todo.append((e,a))
                    if not ok:break
                if ok:
                    assert sorted(perm.values())==list(range(len(g)))
                    yield sign,[perm[i] for i in range(len(g))]

def distances(d,pent):
    out=[]
    for v in pent:
        todo=[v]
        ds={v:0}
        for u in todo:
            for j in d[u]:
                if j not in ds:
                    todo.append(j)
                    ds[j]=ds[u]+1
        out.append(tuple(ds[k] for k in pent))
    return out

def induced(g,faces,pent):
    lookup={tuple(sorted(faces[k])):i for i,k in enumerate(pent)}
    for sign,perm in automorphisms(g):
        yield sign,tuple(lookup[tuple(sorted(perm[j] for j in faces[k]))] for k in pent)

def metric_maps(d):
    n=len(d)
    sig=[sorted(r) for r in d]
    def extend(p):
        t=len(p)
        if t==n:
            yield p
            return
        for v in range(n):
            if v not in p and sig[v]==sig[t] and all(d[t][j]==d[v][w] for j,w in enumerate(p)):
                yield from extend(p+(v,))
    yield from extend(())

def klein(candidates,d):
    I=range(12)
    free=[s for s in candidates if all(i!=s[i] and i==s[s[i]] for i in I)]
    for u,v in combinations(free,2):
        if any(u[v[i]]!=v[u[i]] or u[i]==v[i] for i in I):continue
        orbits=[]
        seen=set()
        for i in I:
            if i in seen:continue
            points=(i,u[i],v[i],u[v[i]])
            orbits.append(points)
            seen.update(points)
        assert len(orbits)==3 and len(seen)==12
        assert all(d[x][y]==d[s[x]][s[y]] for s in [u,v] for x in I for y in I)
        return orbits

def formula(d,o):
    a,b,c=o
    # Keep C fixed. Set the origins of A and B to minimize the
    # costs to the origin of C. Addition in the group is XOR.
    def align(x):
        k=min(range(4),key=lambda j:d[x[j]][c[0]])
        return tuple(x[i^k] for i in range(4))
    a,b=align(a),align(b)
    def row(x,y):
        z=[d[x[0]][j] for j in y]
        assert all(d[u][v]==z[i^j] for i,u in enumerate(x) for j,v in enumerate(y))
        return z
    p,q,r=row(b,c),row(c,a),row(a,b)
    assert p[0]==min(p) and q[0]==min(q)
    A,B,C=(min(row(x,x)[1:]) for x in (a,b,c))
    vals=[A+B+C,A+2*p[0],B+2*q[0],C+2*min(r),
          min(p[1:])+q[0]+r[0],p[0]+min(q[1:])+r[0],p[0]+q[0]+min(r[1:])]
    return 2*min(vals),vals

def main(data):
    analysis={tuple(map(int,s.split()[:2])):s.split()[2:] for s in (base/'analysis.txt').read_text().splitlines()}
    counts=Counter()
    for line in (base/'samples.txt').read_text().splitlines():
        code,name=line.split()
        path=data/name
        assert sha256(path.read_bytes()).hexdigest()==code
        for idx,g in enumerate(parse(path),1):
            d,f=dual(g)
            pent=[i for i,ns in enumerate(d) if len(ns)==5]
            phi,_=profile(d)
            w=distances(d,pent)
            rec=analysis[len(g),idx]
            assert phi==int(rec[0])
            action=list(induced(g,f,pent))
            orb=klein([s for sign,s in action if sign==1],w)
            kind='rotations'
            if not orb:
                orb=klein([s for _,s in action],w)
                kind='all automorphisms'
            if not orb:
                orb=klein(list(metric_maps(w)),w)
                kind='distances'
            if not orb:kind='none'
            group='two-level' if rec[-1]=='12' else 'other'
            counts[group,kind]+=1
            if orb:
                y,vals=formula(w,orb)
                assert y==phi
            if group=='other' or not orb:
                print(len(g),idx,phi,kind,' '.join(map(str,vals)) if orb else '-')
    assert sum(counts.values())==len(analysis)==173
    print('Totals')
    for k,v in sorted(counts.items()):print(*k,v)
if __name__=='__main__':main(Path(sys.argv[1]) if len(sys.argv)>1 else Path('.'))

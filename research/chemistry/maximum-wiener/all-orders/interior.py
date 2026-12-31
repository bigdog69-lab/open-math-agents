"""Independent list of short marked discs, using the interior graph of the disc bound.

This cross-check builds from the center toward the boundary. It does not
use the fan-peeling functions for generation.
"""
from functools import cache
from collections import Counter,defaultdict
from itertools import combinations,product
import sys

isolated_only = False


def edges(m):
    return {(min(i,(i+1)%m),max(i,(i+1)%m)) for i in range(m)}


def forms(F,d):
    return tuple(sorted(tuple(sorted(d[x] for x in v)) for v in F))


def canonical(m,F):
    # Keep the rim labels. Order the inner vertices by discovery across
    # their first edge when flooding triangles from the marked boundary edge.
    neighbors=defaultdict(list)
    for f in F:
        for a,b in combinations(sorted(f),2):
            neighbors[a,b].append(next(c for c in f if c!=a and c!=b))
    named={i:i for i in range(m)}
    traverse=[(0,1,-1)]
    done=set()
    for i,j,last in traverse:
        for k in neighbors[min(i,j),max(i,j)]:
            if k==last:
                continue
            key=tuple(sorted((i,j,k)))
            if key in done:
                continue
            done.add(key)
            if k not in named:
                named[k]=len(named)
            traverse.extend([(i,k,j),(k,j,i)])
    assert len(done)==len(F)
    return forms(F,named)


def insert(pool,m,F):
    # A necessary face count test before building any more data.
    if len(F)>(0,0,0,1,2,5,16,29,44,61,80)[m]:
        return
    incidence=Counter(i for f in F for i in f)
    if not all(incidence[i] in (5,6) for i in incidence if i>=m):
        return
    if sum(k==5 for i,k in incidence.items() if i>=m)>5:
        return
    if any(not 1<=incidence[v]<=5 for v in range(m)):
        return
    # Require a simplicial disc with the fixed boundary. All candidates
    # have been glued from two discs or built around an outer walk.
    e=Counter(x for f in F for x in combinations(sorted(f),2))
    if any(a==b for a,b in e) or max(e.values())>2:
        return
    if {k for k,t in e.items() if t==1}!=edges(m):
        return
    if len(incidence)-len(e)+len(F)!=1:
        return
    if len({tuple(sorted(f))for f in F})!=len(F):
        return
    if isolated_only:
        # Only strict interior sites have their final degrees so far.
        pent={x for x,d in incidence.items() if x>=m and d==5}
        if any(i in pent and j in pent for i,j in e):
            return
    pool.add(canonical(m,F))


def rename(W,F):
    d={}
    for i in W+tuple(sorted(set(x for f in F for x in f))):
        d.setdefault(i,len(d))
    return tuple(d[i] for i in W),forms(F,d)


@cache
def walks(a):
    # Outer boundary walk and all its internal triangles. Split at a
    # repeated vertex, allowing a single edge traversed in both directions.
    if a==0:return {((0,),())}
    if a==1:return set()
    if a==2:return {((0,1),())}
    out={(tuple(range(a)),F) for F in catalog(a)}
    for k in range(2,a-1):
        for (U,F),(V,G) in product(walks(k),walks(a-k)):
            d={0:0}
            offset=1+max(U+tuple(x for f in F for x in f))
            for x in V+tuple(z for f in G for z in f):
                if x not in d:d[x]=offset+len(d)-1
            W=U+tuple(d[i] for i in V)
            H=F+forms(G,d)
            for j in range(a):out.add(rename(W[j:]+W[:j],H))
    return out


@cache
def catalog(m):
    if m==3:return {((0,1,2),)}
    pool=set()
    # All possible chords.
    for k in range(2,m-1):
        for F,G in product(catalog(k+1),catalog(m-k+1)):
            u={i:i for i in range(k+1)}
            off=m
            for x in sorted(set(z for f in F for z in f)):
                if x not in u:u[x]=off;off+=1
            v=dict(enumerate(list(range(k,m))+[0]))
            for x in sorted(set(z for f in G for z in f)):
                if x not in v:v[x]=off;off+=1
            H=forms(F,u)+forms(G,v)
            for j in range(m):
                insert(pool,m,forms(H,{i:(i+j)%m if i<m else i for i in range(off)}))
    # In the absence of a chord, interleave the m rim steps with the a
    # interior walk steps. Align the first step with the first rim edge.
    for a in range(m):
        for W,F in walks(a):
            base=[tuple(m+x for x in f)for f in F]
            # For a nontrivial interior walk, each occurrence of
            # x on the walk already receives two adjacent triangles.
            # Allocate the outer steps to visits to x. This enumerates
            # precisely the interleavings with the right inner degrees.
            if not a:
                if m in (5,6):
                    insert(pool,m,[(j,(j+1)%m,m) for j in range(m)])
                continue
            deg=Counter(x for f in F for x in f)
            deg.update(W);deg.update(W)
            if max(deg.values())>6:continue
            def allocations(i,n):
                if i==a:
                    if not n:yield ()
                    return
                x=W[i]
                least=0 if x in W[i+1:] else max(0,5-deg[x])
                for count in range(least,min(n,6-deg[x])+1):
                    deg[x]+=count
                    for suffix in allocations(i+1,n-count):
                        yield (count,)+suffix
                    deg[x]-=count
            for R in allocations(0,m):
                # Start at any inner step and rotate the resulting rim.
                H=base.copy()
                i=0
                for j,r in enumerate(R):
                    for _ in range(r):
                        H.append((i,m+W[j],(i+1)%m))
                        i=(i+1)%m
                    H.append((i,m+W[j],m+W[(j+1)%a]))
                assert i==0
                for j in range(m):
                    insert(pool,m,[tuple((x+j)%m if x<m else x for x in f)for f in H])
    return pool


def fits(F,deg):
    # With the rim already supplied, a site incident to j cap triangles
    # has exactly j-1 additional neighbors in the cap.
    m=len(deg)
    n=Counter(i for f in F for i in f)
    if not all(d+n[i]-1 in (5,6) for i,d in enumerate(deg)):return False
    if isolated_only:
        P={i for i,d in n.items() if (d if i>=m else deg[i]+d-1)==5}
        if any(len(P.intersection(f))>1 for f in F):return False
    return True


def level_degrees(p,q):
    m=p+q
    levels=[(p*i)%m for i in range(m)]
    return [3+(x>=p)+(x>=q) for x in levels],levels


def main():
    import discs
    from ipcaps import isolated
    global isolated_only
    assert sys.argv[1:] in ([],['--isolated'])
    isolated_only = len(sys.argv)>1
    print('Interior pentagon isolation filter', isolated_only)
    for m in range(3,11 if isolated_only else 10):
        allF=catalog(m)
        print('width',m,'rooted discs with <=5 interior pentagons',len(allF),
              'sizes',*sorted(Counter(map(len,allF)).items()),flush=True)
        for p in range(m//2+1):
            q=m-p
            deg,levels=level_degrees(p,q)
            mark=levels.index(max(levels))
            expected={F for F in allF if fits(F,deg) and
                      deg[mark]+sum(mark in f for f in F)-1==5}
            check=[F for F in discs.caps(p,q) if not isolated_only or isolated(F,p,q)]
            assert len(expected)==len(check)
            assert {canonical(m,F) for F in check}==expected
            if p:
                # Rule out chords with a pentagon already on the rim
                # at the attempted move. The all-hexagon case is
                # impossible by the open-arc argument in the text.
                for a,x in enumerate(levels):
                    if x!=max(levels):continue
                    for F in allF:
                        if not fits(F,deg):continue
                        extra={u for f in F if a in f for u in f}
                        extra-={a,(a+1)%m,(a-1)%m}
                        assert all(u>=m for u in extra)
                    deg[a]=3
                    deg[(a-1)%m]+=1
                    deg[(a+1)%m]+=1
            print('verified',p,q,len(expected),flush=True)
    print('PASS independent disc comparison')


if __name__=='__main__':
    assert __debug__
    main()

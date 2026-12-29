"""Check the proposed counterexamples by forced edges and independence on trees.

Only integer arithmetic and the Python standard library are needed. A second
program, exhaust.py, exhausts all perfect matchings of the two small cases.
"""
from collections import Counter
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def pair(a,b):
    return min(a,b),max(a,b)


def unique_pairs(L):
    assert all(len(x) == 2 and all(type(v) is int for v in x) for x in L)
    S = set(map(tuple,L))
    assert len(S) == len(L)
    return S


def parts(G):
    left = set(G)
    while left:
        L = [left.pop()]
        for x in L:
            for y in G[x]:
                if y in left:
                    left.remove(y)
                    L.append(y)
        yield L


def independent(G):
    # Compute size and number of maximum independent sets in a forest.
    size,ways = 0,1
    for tree in parts(G):
        assert sum(len(G[v]) for v in tree) == 2*(len(tree)-1)
        dp = {}
        for v in reversed(tree):
            take,skip = (1,1),(0,1)
            for w in G[v]:
                if w not in dp:
                    continue
                a,b = dp[w]
                take = take[0]+b[0],take[1]*b[1]
                m = best(a,b)
                skip = skip[0]+m[0],skip[1]*m[1]
            dp[v] = take,skip
        s,w = best(*dp[tree[0]])
        size,ways = size+s,ways*w
    return size,ways


def best(a,b):
    if a[0] == b[0]:
        return a[0],a[1]+b[1]
    return max(a,b)


def strip(G):
    # At a leaf, every perfect matching contains its only incident edge.
    free = set(G)
    leaves = [v for v in G if len(G[v]) == 1]
    forced = set()
    while leaves:
        v = leaves.pop()
        if v not in free:
            continue
        w, = G[v] & free
        forced.add(pair(v,w))
        free.difference_update([v,w])
        for x in (G[v] | G[w]) & free:
            if len(G[x] & free) == 1:
                leaves.append(x)
    return forced,{v:G[v] & free for v in free}


def verify(file):
    d = json.loads(file.read_text())
    H = unique_pairs(d["hexagons"])
    V = unique_pairs(d["vertices"])
    index = {tuple(v):i for i,v in enumerate(d["vertices"])}
    ids = set(range(len(V)))
    E = set()
    faces,hit,F = {},{i:set() for i in ids},{}
    for f in H:
        x,y = 2*f[0]+f[1],3*f[1]
        ring = [index[w] for w in [(x+1,y+1),(x,y+2),(x-1,y+1),
                                    (x-1,y-1),(x,y-2),(x+1,y-1)]]
        faces[f] = set(ring)
        F[f] = {pair(ring[i-1],ring[i]) for i in range(6)}
        E.update(F[f])
        for i in ring:
            hit[i].add(f)
    assert all(hit.values())
    # All cells are joined by edge gluings. Euler excludes extra bounded faces.
    dual = {f:{h for i in faces[f] for h in hit[i]}-{f} for f in H}
    assert all(len(F[f]&F[g]) == 1 for f in H for g in dual[f])
    assert len(list(parts(dual))) == 1 and len(V)-len(E)+len(H) == 1
    G = {v:set() for v in ids}
    for a,b in E:
        G[a].add(b)
        G[b].add(a)

    M = unique_pairs(d["matching"])
    N = unique_pairs(d["secondMatching"])

    def perfect(L,U):
        assert L <= E and len(L)*2 == len(U) and {v for e in L for v in e} == U

    for L in M,N:
        perfect(L,ids)
    P = {f for f in H if len(M & F[f]) == 3}
    assert P == unique_pairs(d["alternating"])
    # A matching that keeps every face of P alternating can use only edges
    # whose endpoints belong to exactly the same faces of P.
    allowed = {v:{w for w in G[v] if P & hit[v] == P & hit[w]} for v in ids}
    forced,rest = strip(allowed)
    assert not rest and forced == M

    S = unique_pairs(d["selected"])
    assert S <= P and all(not (dual[f]&S) for f in S)
    a,ways = independent({f:P&dual[f] for f in P})
    assert a == len(S)

    free = {v for v in ids if not S & hit[v]}
    # Check two different perfect matchings directly on the residual graph.
    deletions = []
    for L in M,N:
        reduced = {e for e in L if all(v in free for v in e)}
        perfect(reduced,free)
        deletions.append(reduced)
    assert deletions[0] != deletions[1]
    # Count them all. The only components after peeling are even cycles.
    _,K = strip({v:G[v] & free for v in free})
    assert all(len(e) == 2 for e in K.values())
    cycles = list(parts(K))
    assert len(cycles) == len(d["cycles"]) > 0
    assert {frozenset(c) for c in cycles} == {frozenset(c) for c in d["cycles"]}
    for j,c in enumerate(d["cycles"]):
        assert len(c) == len(set(c)) == 30
        assert all(type(v) is int and c[i-1] in K[v] for i,v in enumerate(c))
        if j == 0:
            assert M ^ N == {pair(c[i-1],v) for i,v in enumerate(c)}
    # Verify also the paths in the hand proof of maximality.
    J = {v for v in ids if not P & hit[v]}
    left = {v:G[v] & J for v in J}
    q = list(parts(left))
    assert len(q) == len(cycles)
    assert all(Counter(len(left[v]) for v in z) == {2:26,1:2} for z in q)
    print(file.name, len(H), "hexagons,", len(V), "vertices,", len(E), "edges")
    print("All",len(M),"pairs forced by the",len(P),"alternating faces.")
    print("Maximum disjoint size",a,"with",ways,"optimal selection(s).")
    print("Remaining perfect matchings",2**len(cycles))
    print("PASS")


if __name__ == "__main__":
    here = Path(__file__).parent
    inputs = [Path(p) for p in sys.argv[1:]] or [here/name for name in
                                              ("answer.json","small.json","pair.json")]
    for file in inputs:
        verify(file)

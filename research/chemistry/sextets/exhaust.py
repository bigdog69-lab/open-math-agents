"""Independent check for the 18- and 19-cell examples by full enumeration.

Represent each vertex by the three lattice cells meeting there, including
cells outside the graph. Identify a side by the two vertices it joins.
"""
from itertools import combinations
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def matchings(G,U):
    if not U:
        yield frozenset()
        return
    v = min(U, key=lambda x:len(U & G[x]))
    for w in U & G[v]:
        e = frozenset((v,w))
        for z in matchings(G,U-e):
            yield z | {e}


def analyze(file):
    data = json.loads(file.read_text())
    cells = set(map(tuple,data["hexagons"]))
    nodes,incidence = {},{}
    for a,b in cells:
        around = [(a,b+1),(a+1,b),(a+1,b-1),(a,b-1),(a-1,b),(a-1,b+1)]
        vertices = [frozenset(((a,b),around[j],around[j-1])) for j in range(6)]
        nodes[a,b] = set(vertices)
        incidence[a,b] = {frozenset((v,vertices[j-1])) for j,v in enumerate(vertices)}
    V = set.union(*nodes.values())
    E = set.union(*incidence.values())
    G = {v:set().union(*(e for e in E if v in e))-{v} for v in V}
    assert len(V)-len(E)+len(cells) == 1
    # Check connectivity after every vertex deletion.
    for v in V:
        U = V-{v}
        L = [U.pop()]
        for x in L:
            for y in U & G[x]:
                U.remove(y)
                L.append(y)
        assert not U

    # The vertex location is the barycenter of the three centers.
    def loc(v):
        a = sum(2*i+j for i,j in v)
        b = sum(j for i,j in v)
        assert a%3 == 0
        return a//3,b
    point = {loc(v):v for v in V}
    assert len(point) == len(V) and set(point) == set(map(tuple,data["vertices"]))
    labels = [point[tuple(q)] for q in data["vertices"]]

    def map_edges(key):
        return frozenset(frozenset((labels[i],labels[j])) for i,j in data[key])

    def alt(m):
        return {f for f in cells if len(m & incidence[f]) == 3}

    M,N = map_edges("matching"),map_edges("secondMatching")
    P = alt(M)
    assert P == set(map(tuple,data["alternating"]))
    total,keep = 0,0
    seen = set()
    possible,always = set(),E.copy()
    for m in matchings(G,V):
        total += 1
        possible.update(m)
        always.intersection_update(m)
        if m in (M,N):
            seen.add(m)
        if P <= alt(m):
            assert m == M
            keep += 1
    assert possible == E and not always
    print("No fixed edges.")
    assert keep == 1 and seen == {M,N}
    free = lambda T: V-{v for f in T for v in nodes[f]}
    S = set(map(tuple,data["selected"]))
    opt = [set(T) for k in range(len(S),len(P)+1) for T in combinations(P,k)
           if len(free(T)) == len(V)-6*k]
    assert S in opt and all(len(t) == len(S) for t in opt)
    if len(cells) == 19:
        assert opt == [S]
    U = free(S)
    residual = set(matchings(G,U))
    assert len(residual) == 2
    assert residual == {frozenset(e for e in m if e <= U) for m in (M,N)}
    print(file.name, total, "perfect matchings,",keep,"preserves P,",
          len(opt),"optimal selection(s),",len(residual),"residual matchings.")
    print("PASS")


if __name__ == "__main__":
    for name in ("answer.json","small.json"):
        analyze(Path(__file__).with_name(name))

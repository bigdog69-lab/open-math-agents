"""Generate the 19-hexagon counterexample, the 18-hexagon variant, and the family.

Axial hexagon (i,j) has center (2i+j, 3j) on the integer coordinate grid.
Scale by (sqrt(3)/2, 1/2) to obtain regular hexagons of side one.
"""
from collections import Counter
from pathlib import Path
import argparse
import json

DIRS = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
OFFSETS = ((1,1),(0,2),(-1,1),(-1,-1),(0,-2),(1,-1))
BRIDGE = ((0,-4),(1,-5),(2,-5),(3,-6),(4,-6))


def add(a,b):
    return a[0]+b[0], a[1]+b[1]


def corners(f):
    i,j = f
    return [add((2*i+j,3*j),u) for u in OFFSETS]


def bond(a,b):
    return (a,b) if a < b else (b,a)


def sides(f):
    v = corners(f)
    return [bond(v[i-1],v[i]) for i in range(6)]


def rim(core, start):
    outside = {e for e,count in Counter(e for f in core for e in sides(f)).items()
               if count == 1}
    assert start in outside
    walk = list(start)
    while True:
        a,b = walk[-2:]
        c, = [v for e in outside if b in e and a not in e for v in e if v != b]
        if c == walk[0]:
            break
        assert c not in walk
        walk.append(c)
    assert len(walk) == len(outside) == 30
    return walk


def chain_edges(walk):
    return [bond(a,b) for a,b in zip(walk, walk[1:]+walk[:1])]


def make(n=1, short=False):
    if n < 1 or (short and n != 1):
        raise ValueError("Use n >= 1. The short variant has one copy.")
    cells,selected,alternating,matching = set(),set(),set(),set()
    cycles = []
    for i in range(n):
        def shift(f):
            return add(f,(6*i,-3*i))
        a,b = shift((0,0)),shift((-1,-2))
        leaves = {add(a,d) for d in DIRS[1::2]}
        core = leaves | {a}
        patch = core | {add(f,d) for f in core for d in DIRS}
        ends = {shift((-2,-2))}
        if not short:
            ends.add(shift((0,-3)))
        cells.update(patch | ends | {b})
        alternating.update(core | ends | {b})
        selected.update(leaves | ends)
        walk = rim(patch, sides(b)[1])
        cycles.append(walk)
        matching.update(chain_edges(walk)[::2])
        for f in core | ends | {b}:
            matching.update(sides(f)[int(f in (a,b))::2])
        if i < n-1:
            for j,xy in enumerate(BRIDGE):
                f = shift(xy)
                cells.add(f)
                alternating.add(f)
                if j%2:
                    selected.add(f)
                matching.update(sides(f)[1-j%2::2])
    vertices = sorted({v for f in cells for v in corners(f)})
    index = {v:i for i,v in enumerate(vertices)}

    def ids(edges):
        return sorted([index[u],index[v]] for u,v in edges)

    second = matching ^ set(chain_edges(cycles[0]))
    return dict(hexagons=sorted(cells), vertices=vertices, matching=ids(matching),
                alternating=sorted(alternating), selected=sorted(selected),
                secondMatching=ids(second), cycles=[[index[v] for v in c] for c in cycles])


def encode(data):
    # Group small integer tuples into readable lines.
    lines = []
    for k,v in data.items():
        size = 1 if k == "cycles" else 6
        rows = [", ".join(map(json.dumps,v[i:i+size])) for i in range(0,len(v),size)]
        lines.append('  "' + k + '": [\n    ' + ',\n    '.join(rows) + '\n  ]')
    return "{\n" + ",\n".join(lines) + "\n}\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new JSON file")
    parser.add_argument("-n", type=int, default=1)
    parser.add_argument("--short", action="store_true")
    args = parser.parse_args()
    with args.output.open("x") as out:
        out.write(encode(make(args.n, args.short)))

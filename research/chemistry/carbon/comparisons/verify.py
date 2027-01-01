"""Independently re-evaluate all comparison graphs using unweighted distances."""
from collections import Counter
from pathlib import Path
import csv, re


if not __debug__:
    raise RuntimeError("Enable assertions")


def read_graphs():
    rows = {n:[] for n in range(101,241)}
    with open("graphs.csv",encoding="utf8") as data:
        for r in csv.DictReader(data):
            n,i = int(r['n']),int(r['vertex'])
            assert i == len(rows[n])
            rows[n].append([int(r[f'neighbor{j}']) for j in range(4)])
    return rows


def read_lean(lo):
    data = Path(f"Comparisons{lo}.lean").read_text(encoding="utf8")
    codes = {}
    route = r"private theorem ok(\d+) : Cert \1 :=\s+record (0x[0-9a-f]+) (\d+) "
    for n,g,z in re.findall(route,data):
        n = int(n)
        assert n not in codes
        codes[n] = int(g,16),int(z)
    assert sorted(codes) == list(range(lo,181 if lo==101 else 241))
    return codes


def verify(n,edges,datum):
    assert len(edges) == n
    word,z = datum
    assert word.to_bytes(4*n, "little") == bytes(x for row in edges for x in row)
    assert all(len(set(x)) == len(x) == 4 for x in edges)
    for i,row in enumerate(edges):
        for j in row:
            assert 0 <= j < n and i != j and i in edges[j]
    # Simultaneously advance all sets of vertices reachable in at most r steps.
    balls = [{i} for i in range(n)]
    count = Counter({0:n})
    for r in range(1,7):
        reach = [set.union(balls[i],*(balls[j] for j in row))
                 for i,row in enumerate(edges)]
        count[r] = sum(len(v)-len(w) for v,w in zip(reach,balls))
        balls = reach
        if all(len(v) == n for v in balls):
            break
    assert all(len(v) == n for v in balls)
    assert count[0] == n and count[1] == 4*n and sum(count.values()) == n*n
    assert max(count) <= 6 and all(count[j]%2 == 0 for j in range(1,7))
    w = sum(i*t for i,t in count.items())//2
    if n <= 180:
        a, b = 36, 76*n*n-1090*n-34190
    else:
        a, b = 12, 26*n*n-69*n-71697
    assert 2*w == z and a*w < b
    return (n,w,(b-1)//a,b-a*w,max(count),*(count[i]//2 for i in range(1,7)))


if __name__ == "__main__":
    rows = read_graphs()
    codes = read_lean(101) | read_lean(181)
    output = [verify(n,rows[n],codes[n]) for n in range(101,241)]
    with open("distances.csv",encoding="utf8") as f:
        reader = csv.reader(f)
        expected = ["vertices","W","max_permitted_W","strict_slack","diameter"]
        assert next(reader) == expected + [f"distance_{i}" for i in range(1,7)]
        assert [tuple(map(int,line)) for line in reader] == output
    for group in [output[:80],output[80:]]:
        m = min(group,key=lambda r:r[3])
        print(f"PASS {group[0][0]} to {group[-1][0]} ({len(group)} graphs).")
        print("Smallest strict slack",m[3],"at n =",m[0])
        print("Diameters",sorted(Counter(row[4] for row in group).items()))

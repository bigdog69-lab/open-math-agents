"""Independent shortest path and certificate check. Run from the package root."""
from pathlib import Path
from collections import Counter, deque
import re

base = Path(__file__).resolve().parent

def graph(n):
    g = [list(map(int, row.split())) for row in (base / f"g{n}.txt").read_text().splitlines()]
    assert len(g) == n
    for i, row in enumerate(g):
        assert len(row) == len(set(row)) == 3 and i not in row
        assert all(0 <= j < n and i in g[j] for j in row)
    counts = Counter()
    packed = 0
    for i in range(n):
        d, hop = {i: 0}, {i: 0}
        q = deque([i])
        while q:
            a = q.popleft()
            for z in g[a]:
                if z not in d:
                    d[z], hop[z] = d[a]+1, (z if i == a else hop[a])
                    q.append(z)
        assert len(d) == n
        for j in range(n):
            if i != j:
                assert 1 <= d[j] <= 8
                packed |= ((d[j]-1)*64 + hop[j]) << (9*(i*n+j))
            if i < j:
                counts[d[j]] += 1
    assert sum(counts.values()) == n*(n-1)//2
    return packed, sum(k*v for k,v in counts.items()), [counts[i] for i in range(1,max(counts)+1)]

if __name__ == "__main__":
    lean = (base/'CubicWitness.lean').read_text()
    for n,w in [(40,2474), (42,2783), (44,3102)]:
        code, W, counts = graph(n)
        assert W == w and len(counts) == 5
        label = re.search(f"theorem witness{n} : .*?code := (0x[0-9a-f]+)", lean, re.S)[1]
        assert int(label,16) == code
        check = (base/'CubicComparison.lean').read_text()
        other = re.search(f"theorem witness{n} : .*?code := (0x[0-9a-f]+)", check, re.S)[1]
        assert int(other,16) == code
        barrier = n*(4*n-37)//2 + 2*n - 40
        assert W < barrier
        print(f"{n} vertices. Pair counts at distances 1–5: {counts}. W = {W}, below {barrier}.")

"""Independent check of the graph data and all certificate bytes. Standard Python 3."""
from pathlib import Path
from collections import Counter, deque
import csv
import re
base = Path(__file__).resolve().parent
proof = (base / 'CarbonSkeleton.lean').read_text()
rows = []
for n in range(5, 53):
    A = [list(map(int, s.split())) for s in (base/'graphs'/f'{n}.txt').read_text().splitlines()]
    assert len(A) == n
    for i, row in enumerate(A):
        assert len(set(row)) == len(row) == 4 and i not in row
        assert all(0 <= j < n and i in A[j] for j in row)
    num = re.search(r'theorem witness'+str(n)+r'\s*:.*?code := (0x[0-9a-f]+)', proof, re.S)
    encoded = int(num[1],16)
    counts = Counter()
    for i in range(n):
        dist, first = {i:0},{i:0}
        todo = deque([i])
        while todo:
            v = todo.popleft()
            for u in A[v]:
                if u not in dist:
                    dist[u],first[u] = dist[v]+1,(u if i==v else first[v])
                    todo.append(u)
        assert len(dist)==n and max(dist.values())<=4
        for j in range(n):
            code = 0 if j==i else 64*(dist[j]-1)+first[j]
            assert encoded & 255 == code, (n,i,j)
            encoded >>= 8
            if j>i: counts[dist[j]] += 1
    assert not encoded and sum(counts.values())==n*(n-1)//2
    w = sum(d*c for d,c in counts.items())
    # Integer lower bounds actually used in the Lean proof, in unordered units.
    B=(3*n*n-23*n)//2
    if n<=15: bound=n*(n-3)+1
    elif n==16: bound=211
    elif n==17: bound=248
    elif n<=41: bound=B+5
    elif n<=45: bound=B+7+2*n-72
    elif n<=50: bound=B+7+2*n-38
    elif n==51: bound=B+12+3*n-81
    else: bound=B+12+4*n-130
    assert w < bound, (n,w,bound)
    rows.append([n, *[counts[i] for i in range(1,5)], w, bound, bound-w, 'both' if n<=45 else 'four'])
with (base/'witnesses.csv').open('w', newline='') as f:
    out = csv.writer(f)
    out.writerow(['vertices','distance_1','distance_2','distance_3','distance_4','wiener','lower_bound_used','margin','deficit_cases'])
    out.writerows(rows)
print('Verified 48 graphs and all packed certificate entries. All comparisons are strict.')

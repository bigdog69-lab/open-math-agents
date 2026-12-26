"""Independent BFS audit of every route table in CarbonExtended.lean.

Usage: python3 verify.py
If the older graphs/ directory is present, compare every edge with the source.
"""
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run with Python assertions enabled")
here = Path(__file__).resolve().parent
source = (here / 'CarbonExtended.lean').read_text(encoding='utf-8')
tables = re.findall(r'theorem win(\d+) : Below (\d+) \(2 \* cap (\d+)\) :=\s+'
                    r'ofBound \(code := (0x[a-f0-9]+)\) \(by decide \+kernel\)', source)
orders = list(range(5, 48)) + [49]
assert list(map(lambda record: int(record[0]), tables)) == orders

def bounds(n):
    if n <= 17:
        v = n*(n-3) + 1 + max(0, 2*n-24)
        return v, v
    base = n*(3*n-23)//2
    return (base + 7 + max(0, n-27) + 3*max(0, n-45),
            base + 8 + 2*max(0, n-36) + 4*max(0, n-48))

def read(n, number):
    raw = number.to_bytes(n*n, 'little')
    cert = [[0 if i == j else 1 + (raw[n*i+j] >> 6)
             for j in range(n)] for i in range(n)]
    adj = [{j for j in range(n) if row[j] == 1} for row in cert]
    for i, row in enumerate(adj):
        assert len(row) == 4 and i not in row
        assert all(i in adj[j] for j in row)
    for start in range(n):
        queue = [start]
        d = {start: 0}
        for i in queue:
            for j in adj[i]:
                if j not in d:
                    queue.append(j)
                    d[j] = d[i] + 1
        assert len(d) == n
        for j in range(n):
            assert cert[start][j] == d[j]
            if j != start:
                hop = raw[n*start+j] & 63
                assert hop in adj[start]
                assert cert[hop][j] == d[j] - 1
    return adj, cert

print('order,wiener,single_lower,pair_lower,pairs_d1,pairs_d2,pairs_d3,pairs_d4')
for a, b, c, payload in tables:
    assert a == b == c
    n = int(a)
    adj, dist = read(n, int(payload, 16))
    old = here.parent / 'graphs'
    if n >= 46 or old.exists():
        path = here / f'witness{n}.txt' if n >= 46 else old / f'{n}.txt'
        original = [list(map(int, line.split())) for line in path.read_text().splitlines()]
        assert len(original) == n
        assert all(len(v) == 4 and set(v) == adj[i] for i, v in enumerate(original))
    lengths = [x for i, row in enumerate(dist) for x in row[:i]]
    w = sum(lengths)
    first, pair = bounds(n)
    assert w < first and (n > 46 or w < pair)
    if n > 45:
        assert w == {46:2672, 47:2805, 49:3078}[n]
    print(n, w, first, pair, *(lengths.count(i) for i in range(1,5)), sep=',')

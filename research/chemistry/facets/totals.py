"""Verify coverage, counts and caps. No inference from wall-clock times."""

from pathlib import Path
import sys
from tables import numbers, exceptional

assert __debug__
f = Path(sys.argv[1] if len(sys.argv) > 1 else "counts.log")
rows = f.read_text().splitlines()
cases = [(n, "general") for n in numbers] + [(n, "fixed") for n in exceptional]
assert len(rows) == len(cases)
totals = [0] * 5
for entry, line in zip(cases, rows):
    n, kind, *rest = line.split()
    assert (int(n), kind) == entry
    starts, nodes, depth, triple, four, boxes, degree = map(int, rest)
    assert 1 <= starts <= nodes < 30000 and (nodes - starts) % 2 == 0
    assert 0 <= depth <= 16 and 4 <= degree <= 56
    assert triple >= 0 and four >= 0 and boxes >= 0
    assert bool(four) == (entry in [(98, "general"), (167, "general")])
    assert bool(boxes) == (entry in [(213, "general"), (230, "general")])
    totals = [x + y for x, y in zip(totals, [starts, nodes, triple, four, boxes])]
assert totals == [1439, 5495, 79669, 678, 101], totals
print("Verified 22 cases in 15 settings")
print("Starting domains, visited nodes, triples, quadruples, witness searches", *totals)
print("Leaves", (totals[0] + totals[1]) // 2)
print("Facet bound", max(int(line.split()[-1]) for line in rows))

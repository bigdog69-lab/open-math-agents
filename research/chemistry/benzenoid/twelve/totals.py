"""Audit the round-robin partition and combine the three checker results."""
import hashlib
import re
from contextlib import ExitStack
from pathlib import Path

if not __debug__:
    raise SystemExit("Please enable Python assertions")

def summarize():
    digests = Path("digests.txt").read_text().splitlines()
    names = ["catalog/order12.txt", "part0", "part1", "part2"]
    assert [line.split()[1] for line in digests] == names
    for line in digests:
        expected, path = line.split()
        assert hashlib.sha256(Path(path).read_bytes()).hexdigest() == expected
    counts = [0]*3
    with ExitStack() as opened:
        full, *parts = [opened.enter_context(open(k, "rb")) for k in names]
        for i, row in enumerate(full):
            assert parts[i%3].readline() == row
            counts[i%3] += 1
        assert all(part.read(1) == b"" for part in parts)
    assert counts == [223195,223195,223194]
    labels = "all with_interior verified unresolved nontrivial_layers assignments".split()
    total = [0]*len(labels)
    for i, count in enumerate(counts):
        record = Path(f"proof{i}.txt").read_text().strip().split()
        assert record[::2] == labels and len(record) == 2*len(labels)
        assert all(re.fullmatch("[0-9]+", n) for n in record[1::2])
        values = list(map(int,record[1::2]))
        assert values[0] == values[2] == count and values[3] == 0
        total = [x+y for x,y in zip(total, values)]
        print("part", i, *record)
    assert total[:4] == [669584,588463,669584,0]
    print("order 12", *(word for pair in zip(labels,total) for word in pair))
    catalogue = [list(map(int,row.split())) for row in Path("catalogue.txt").read_text().splitlines()[1:]]
    assert [r[0] for r in catalogue] == list(range(1,13))
    assert catalogue[-1][2] == total[0] and catalogue[-1][4] == total[1]
    print("orders 1 through 12, hole-free", sum(r[2] for r in catalogue),
          "with interior", sum(r[4] for r in catalogue))

if __name__ == "__main__":
    summarize()


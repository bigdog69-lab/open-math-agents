"""Optional witness search for one Buckygen graph. Verification requires only replay.py."""

from itertools import combinations
from pathlib import Path
from subprocess import run
import sys
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from replay import parse, check

SEEDS = ("RLRLRL", "WRLRLX", "WXRLRL", "WRLWRL", "WRLWXX", "WXWRLX", "WXWXRL", "WXWXWX")
TILES = sorted({s[i:] + s[:i] for s in SEEDS for i in range(6)})
assert len(TILES) == 37


def boundary(a):
    seen = set()
    for u, row in enumerate(a):
        for v in row:
            if (u, v) in seen:
                continue
            i, j = u, v
            sites = []
            while (i, j) not in seen:
                sites.append(i)
                seen.add((i, j))
                i, j = j, a[j][(a[j].index(i) + 1) % 3]
            assert (i, j) == (u, v) and len(sites) in (5, 6)
            yield sites


def solve(a, bound):
    n = len(a)
    edges = sorted((i, j) for i, row in enumerate(a) for j in row if i < j)
    chosen = {e: t + n + 1 for t, e in enumerate(edges)}
    top = n + len(edges)

    def edge(i, j):
        return chosen[min(i, j), max(i, j)]

    with Solver("cadical195") as solver:
        add = solver.add_clause
        for i, row in enumerate(a):
            # Exactly one of being uncovered or using one of the three bonds.
            row_vars = [1 + i] + [edge(i, j) for j in row]
            add(row_vars)
            for x, y in combinations(row_vars, 2):
                add([-x, -y])
        for u, v in edges:
            add([-1 - u, -1 - v])
        on_pentagon = set()
        opposite = [[] for _ in a]
        for face in boundary(a):
            if len(face) == 5:
                on_pentagon.update(face)
                continue
            selectors = []
            for pattern in TILES:
                top += 1
                selectors.append(top)
                for i, v in enumerate(face):
                    p, w = face[i - 1], face[(i + 1) % 6]
                    if pattern[i] == "L":
                        continue  # Already forced by the preceding R.
                    if pattern[i] == "W":
                        t = v + 1
                        if (
                            pattern[(i + 3) % 6] == "W"
                            and pattern[(i + 1) % 6] == "R"
                            and pattern[i - 1] == "L"
                        ):
                            opposite[v].append(top)
                    elif pattern[i] == "R":
                        t = edge(v, w)
                    else:
                        t = edge(v, next(u for u in a[v] if u not in (p, w)))
                    add([-top, t])
            add(selectors)
        for v, choices in enumerate(opposite):
            if v not in on_pentagon:
                add([-1 - v] + choices)
        # At least n - 2*bound uncovered sites.
        cnf = CardEnc.atleast(
            list(range(1, n + 1)), n - 2 * bound, top_id=top, encoding=EncType.totalizer
        )
        solver.append_formula(cnf.clauses)
        if not solver.solve():
            return None
        model = set(solver.get_model())
        bit = "".join("1" if chosen[e] in model else "0" for e in edges)
        assert bit.count("1") <= bound
        return bit


def main():
    if not __debug__:
        raise SystemExit("Use Python without -O")
    if len(sys.argv) != 5 or sys.argv[2] not in ("all", "ipr"):
        raise SystemExit(
            "usage: python3 find.py /path/to/buckygen all|ipr order zero_based_index"
        )
    path, group, order, index = sys.argv[1:]
    n, idx = int(order), int(index)
    assert 20 <= n <= 254 and n % 2 == 0 and idx >= 0
    ipr = group == "ipr"
    cmd = [str(Path(path).resolve(strict=True)), str(n) + "d", "-d", "-q"] + (
        ["-I"] if ipr else []
    )
    raw = run(cmd, check=True, capture_output=True).stdout
    assert raw.startswith(b">>planar_code<<") and len(raw) >= 15 + (idx + 1) * (
        4 * n + 1
    )
    a = parse(n, memoryview(raw)[15 + idx * (4 * n + 1) :])
    k = n // 3
    bit = solve(a, k)
    if bit is None and not ipr and n % 3 == 2:
        bit = solve(a, k + 1)
    if bit is None:
        raise SystemExit(
            "No clean witness found at the specified bound. The unrestricted problem may have one."
        )
    x, h = check(a, bit, ipr)
    print("size", bit.count("1"), "excess", x, "exceptional darts", h)
    print(format(int(bit, 2), "x"))


if __name__ == "__main__":
    main()

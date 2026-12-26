"""Check explicit dimer packings on Buckygen 1.1 streams. Python >= 3.10, standard library only."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
from subprocess import run
import sys


def check26(edges):
    """An independent exhaustive lower bound at n=26. State = unused vertices."""
    masks = [(1 << a) | (1 << b) for a, b in edges]
    calls = Counter()

    def rec(free, left):
        calls[left] += 1
        # A matching is maximal iff no edge remains completely free.
        rem = [e for e in masks if e & free == e]
        if not rem:
            return True
        if not left:
            return False
        # Every maximal extension covers at least one endpoint of the first free edge.
        return any(rec(free ^ e, left - 1) for e in rem if e & rem[0])

    assert not rec((1 << 26) - 1, 8)
    return sum(calls.values())


def parse(n, data):
    assert data[0] == n
    a = []
    for j in range(n):
        assert data[j * 4 + 4] == 0
        vs = tuple(u - 1 for u in data[j * 4 + 1 : j * 4 + 4])
        assert len(set(vs)) == 3 and all(0 <= v < n and v != j for v in vs)
        a.append(vs)
    assert all(i in a[j] for i, r in enumerate(a) for j in r)
    seen = {0}
    q = [0]
    for v in q:
        for w in a[v]:
            if w not in seen:
                seen.add(w)
                q.append(w)
    assert len(q) == n
    return a


def check(a, bit, ipr):
    n = len(a)
    edges = sorted((i, j) for i, r in enumerate(a) for j in r if i < j)
    assert len(edges) == 3 * n // 2 and len(bit) == len(edges) and set(bit) <= set("01")
    mate = {}
    for b, (i, j) in zip(bit, edges, strict=True):
        if b == "1":
            assert i not in mate and j not in mate
            mate[i] = j
            mate[j] = i
    assert all(u in mate or v in mate for u, v in edges)
    excess = 3 * bit.count("1") - n
    assert -6 <= excess <= (0 if ipr else 1)
    if n == 26:
        calls = check26(edges)
        assert bit.count("1") == 9
        print(f"C26 saturation number 9, ruled out size <= 8 in {calls} calls")
    faces = {}
    cycles = []
    for u, v in edges:
        for pair in ((u, v), (v, u)):
            if pair in faces:
                continue
            t = pair
            r = []
            while t not in faces:
                faces[t] = len(cycles)
                i, j = t
                r.append(i)
                t = j, a[j][(a[j].index(i) + 1) % 3]
            assert t == pair and len(r) in (5, 6) and len(set(r)) == len(r)
            cycles.append(r)
    sizes = list(map(len, cycles))
    assert len(sizes) == 2 + n // 2 and sizes.count(5) == 12
    dual = {tuple(sorted([faces[i, j], faces[j, i]])) for i, j in edges}
    assert len(dual) == len(edges) and all(i != j for i, j in dual)
    if ipr:
        assert all(sizes[i] == 6 or sizes[j] == 6 for i, j in dual)
    # Recompute the two local tests from the cyclic words on faces.
    pent = set()
    count = Counter()
    costs = []
    for face in cycles:
        k = len(face)
        if k == 5:
            pent.update(face)
        x = {
            i
            for i, v in enumerate(face)
            if v in mate and mate[v] not in (face[i - 1], face[(i + 1) % k])
        }
        receivers = {
            v
            for i, v in enumerate(face)
            if v not in mate and ((i - 1) % k in x or (i + 1) % k in x)
        }
        count.update(receivers)
        raw = len(x) - len(receivers)
        assert raw >= k - 6 and (k == 5 or raw == 0)
        costs.append((raw + int(k == 5)) * (30 // k))
    surplus = [count[v] - 2 * int(v not in mate) for v in range(n)]
    assert all(b == 0 or (b == 1 and v in pent) for v, b in enumerate(surplus))
    defect = [costs[f] + 10 * surplus[v] for (v, _), f in faces.items()]
    assert len(defect) == 3 * n and min(defect) >= 0 and max(defect) <= 46
    assert sum(defect) == 60 * excess + 360
    exceptions = sum(sizes[f] == 5 or surplus[v] != 0 for (v, _), f in faces.items())
    return excess, exceptions


def main(exe):
    if not __debug__:
        raise SystemExit("Run Python without -O. The checks use assert.")
    lines = iter(Path(__file__).with_name("witnesses.txt").read_text().splitlines())
    for group, lo, hi in [("all", 20, 66), ("ipr", 60, 108)]:
        total = Counter()
        K = 0
        for n in range(lo, hi + 1, 2):
            name, order, num, digest = next(lines).split()
            assert (name, int(order)) == (group, n)
            ipr = name == "ipr"
            args = [str(exe), str(n) + "d", "-d", "-q"] + (["-I"] if ipr else [])
            raw = run(args, check=True, capture_output=True).stdout
            assert sha256(raw).hexdigest() == digest, (
                f"different enumeration at {name}{n}"
            )
            assert raw.startswith(b">>planar_code<<")
            data = memoryview(raw)[15:]
            assert len(data) == (1 + 4 * n) * int(num)
            by_excess = Counter()
            m = 0
            for _ in range(int(num)):
                a = parse(n, data)
                data = data[1 + 4 * n :]
                word = next(lines)
                bits = format(int(word, 16), f"0{3 * n // 2}b")
                x, k = check(a, bits, ipr)
                by_excess[x] += 1
                m = max(m, k)
            assert not data
            print(name, n, num, m, dict(sorted(by_excess.items())))
            total.update(by_excess)
            K = max(K, m)
        print("Total", group, sum(total.values()), K, dict(sorted(total.items())))
        assert sum(total.values()) == (16098 if group == "all" else 5738)
    assert next(lines, None) is None


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 replay.py /path/to/buckygen")
    main(Path(sys.argv[1]).resolve(strict=True))

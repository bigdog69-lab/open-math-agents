"""Compare marked isomorphism classes from the lattice with the known small examples."""

import sys
from collections import Counter
from pathlib import Path

from analyze import dual, kernel, parse, profile
from lattice import canonical, classify, net


def cases(n):
    f = Path(str(n) + "v.pl")
    ans = {}
    if f.exists():
        for i, a in enumerate(parse(f)):
            v = kernel(a)
            assert 0 not in v
            if set(v) == {1, -2}:
                D = [int(x < 0) for x in v]
                t = canonical(a, D)
                assert t not in ans
                ans[t] = i + 1
    return ans


def check(h):
    n = 12 * (h - 1)
    known = cases(n) if n <= 250 else {}
    found = classify(h)
    assert not set(known) - set(found), (n, len(known), len(found))
    num = 0
    values = Counter()
    for code, hs in found.items():
        a, D = net(*hs[0])
        d, f = dual(a)
        assert all(len(row) in (5, 6) for row in d)
        assert len(a) - 3 * len(a) // 2 + len(d) == 2
        phi, cls = profile(d)
        values[phi] += 1
        assert phi % 2 == 0
        v = kernel(a)
        if not all(v):
            continue
        assert v == [1 - 3 * z for z in D]
        num += 1
        if n <= 250:
            assert code in known, (n, hs)
    return n, len(found), num, len(known), dict(sorted(values.items()))


if __name__ == "__main__":
    for h in range(3, 1 + int(sys.argv[1])):
        print(*check(h), flush=True)

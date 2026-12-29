"""Verify middle-cut certificates using the Johnson intersection numbers.

Run python3 single.py *-anchor.json. Only Python's standard library is used.
The independent recurrence avoids the binomial sums used to design the witnesses.
"""

import json
import sys
from pathlib import Path


def check(condition, where):
    if not condition:
        raise ValueError(where)


def johnson(p, q, j):
    """Return (-1)^b times the distance-b eigenvalue on the j-th space."""
    check(0 <= j <= p <= q, "bad parameters")
    theta = j - (p-j)*(q-j)
    v = [1, theta]
    for b in range(1, p):
        u = (theta + b*(p+q-2*b))*v[b] - (p-b+1)*(q-b+1)*v[b-1]
        t, rem = divmod(u, (b+1)**2)
        check(rem == 0, "nonintegral Johnson eigenvalue")
        v.append(t)
    return v


def verify(data):
    k, d, upper = data["k"], data["scale"], data["upper"]
    check(type(k) is int and k > 0 and type(d) is int and d > 0, "target")
    check(len(upper) == k, "matrix size")
    mat = [[0]*(k+1) for _ in range(k+1)]
    for a, row in enumerate(upper):
        check(len(row) == k-a, "triangle shape")
        for b, v in enumerate(row, a+1):
            check(type(v) is int, "noninteger coefficient")
            mat[a][b], mat[b][a] = v, -v
    slacks = []
    for a in range(k+1):
        for j in range(k+1):
            if a == k and j % 2:
                continue
            val = johnson(k, 2*k-a, j)
            gap = sum(x*y for x, y in zip(val, mat[a]))
            if a == 0:
                gap += d
            if a == k and j == 0:
                gap -= d
            if j == k-a:
                check(gap == 0, ("determinant", k, a))
            else:
                check(gap >= 0, ("negative slack", k, a, j, gap))
                slacks.append(gap)
    print(f"N={2*k}, k={k}, {len(slacks)} off-diagonal checks, minimum {min(slacks)}/{d}")
    return k


if __name__ == "__main__":
    seen = set()
    for filename in sys.argv[1:]:
        for instance in json.loads(Path(filename).read_text()):
            k = verify(instance)
            check(k not in seen, "duplicate parameter")
            seen.add(k)
    print(f"Verified {len(seen)} separate middle cuts.")

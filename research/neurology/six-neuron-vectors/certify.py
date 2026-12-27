"""Emit finite certificates for the absent words of the specified polyhedra.
The separate verify.py does not call this program or a solver.
"""

import json
import math
from pathlib import Path

from check import dot, point, require


def combine(x, a, y, b):
    """Sparse record of the positive row operations made along a derivation."""
    z = {k: a * w for k, w in x.items()}
    for k, w in y.items():
        z[k] = z.get(k, 0) + b * w
    return z


def contradiction(initial, dimension):
    """A positive integer combination giving 0 < 0 or 0 <= a negative number."""
    rows = [(a, b, s, {k: 1}) for k, (a, b, s) in initial.items()]
    for d in range(dimension, -1, -1):
        best = {}
        for a, b, s, trace in rows:
            scale = math.gcd(*a)
            if not scale:
                if b < 0 or b == 0 and s:
                    g = math.gcd(*trace.values())
                    return [0] + [z for k, v in sorted(trace.items()) for z in (k, v // g)]
                continue
            key = tuple(v // scale for v in a)
            if key in best:
                c, (_, q, t, _) = best[key]
                if b * c > q * scale or b * c == q * scale and t >= s:
                    continue
            best[key] = scale, (a, b, s, trace)
        if not best:
            return None
        rows = [val for scale, val in best.values()]

        def cost(j):
            return sum(a[j] > 0 for a, b, s, x in rows) * sum(a[j] < 0 for a, b, s, x in rows)

        j = min(range(d), key=cost)
        nxt, lo, hi = [], [], []
        for a, b, s, x in rows:
            v = a[:j] + a[j + 1 :]
            if a[j] == 0:
                nxt.append((v, b, s, x))
            elif a[j] > 0:
                hi.append((a[j], v, b, s, x))
            else:
                lo.append((-a[j], v, b, s, x))
        for p, a, b, s, x in lo:
            for q, u, v, t, y in hi:
                nxt.append(
                    (
                        tuple(q * i + p * k for i, k in zip(a, u, strict=True)),
                        q * b + p * v,
                        s or t,
                        combine(x, q, y, p),
                    )
                )
        rows = nxt
    raise ValueError("incomplete reduction")


def prove(row, mode):
    d = row["dimension"]
    regions = []
    k = 0
    for group in row["regions"]:
        region = {}
        for vec in group:
            region[k] = tuple(vec[:-1]), vec[-1], mode != "closed"
            k += 1
        regions.append(region)

    def solve(required, inactive):
        x = point(list(required.values()), d)
        if x is None:
            c = contradiction(required, d)
            require(c is not None, "no derivation")
            return c
        for i in inactive:
            if all(
                dot(a, x) < b if mode == "open" else dot(a, x) <= b
                for a, b, _ in regions[i].values()
            ):
                sub = [i + 1]
                rest = [r for r in inactive if r != i]
                for k, (a, b, _) in regions[i].items():
                    more = {k: (tuple(-e for e in a), -b, mode != "open")}
                    child = solve(required | more, rest)
                    if child is None:
                        return None
                    sub.append(child)
                return sub
        return None

    answers = []
    for mask in range(64):
        req = {k: r for i, g in enumerate(regions) if mask >> i & 1 for k, r in g.items()}
        off = sorted(
            [i for i in range(6) if not (mask >> i & 1)], key=lambda i: len(regions[i])
        )
        answers.append(solve(req, off))
    return answers


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    rows = json.loads((root / "inputs.json").read_text(encoding="utf-8"))
    records = []
    for row in rows:
        rec = dict(case=row["case"], source=row["identifier"])
        from verify import modes

        for kind in modes(row):
            rec[kind] = prove(row, kind)
        records.append(json.dumps(rec, ensure_ascii=False, separators=(",", ":")))
        print(len(records), row["case"], row["identifier"], flush=True)
    (root / "exclusions.json").write_text(
        "[\n" + ",\n".join(records) + "\n]\n", encoding="utf-8"
    )

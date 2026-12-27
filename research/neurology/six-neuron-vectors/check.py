"""Produce rational witnesses for each drawing and each applicable convention.

Python 3.10+, standard library only. Run from any directory with inputs.json
beside this program. Coordinates and all elimination steps are exact.
"""

from fractions import Fraction as Q
from pathlib import Path
import csv
import json
import math
import sys


def require(c, text):
    if not c:
        raise ValueError(text)


def dot(a, x):
    return sum(k * r for k, r in zip(a, x, strict=True))


def reduce_rows(rows):
    """Return the tightest lower-dimensional system along common normals.
    A row (a,b,s) denotes a.x < b for s=True, or a.x <= b otherwise.
    """
    best = {}
    for a, b, strict in rows:
        k = math.gcd(*a)
        if k == 0:
            if b < 0 or b == 0 and strict:
                return None
            continue
        normal = tuple(i // k for i in a)
        old = best.get(normal)
        if old is not None:
            val = b * old[0] - old[1] * k
            if val > 0 or val == 0 and old[2] >= strict:
                continue
        best[normal] = k, b, strict
    ans = []
    for normal, (k, b, strict) in best.items():
        g = math.gcd(k, b)
        ans.append((tuple(i * (k // g) for i in normal), b // g, strict))
    return ans


def point(rows, d):
    """Fourier–Motzkin elimination and back substitution. None means infeasible."""
    r = reduce_rows(rows)
    if r is None:
        return None
    if not r:
        return (Q(0),) * d

    def cost(i):
        return sum(a[i] > 0 for a, b, s in r) * sum(a[i] < 0 for a, b, s in r)

    j = min(range(d), key=cost)
    lo, hi, rest = [], [], []
    for a, b, s in r:
        v = a[:j] + a[j + 1 :]
        if not a[j]:
            rest.append((v, b, s))
        elif a[j] > 0:
            hi.append((a[j], v, b, s))
        else:
            lo.append((-a[j], v, b, s))
    # A lower and an upper bound are compatible if the lower one is
    # no larger than the upper one, strictly smaller if either is strict.
    for p, a, b, s in lo:
        for q, u, v, t in hi:
            rest.append((tuple(q * x + p * y for x, y in zip(a, u)), q * b + p * v, s or t))
    x = point(rest, d - 1)
    if x is None:
        return None
    low = max(((dot(a, x) - b) / Q(p) for p, a, b, s in lo), default=None)
    high = min(((b - dot(a, x)) / Q(p) for p, a, b, s in hi), default=None)
    if low is None:
        y = Q(0) if high is None else high - 1
    elif high is None:
        y = low + 1
    else:
        y = (low + high) / 2
    result = x[:j] + (y,) + x[j:]
    require(
        all(dot(a, result) < b if s else dot(a, result) <= b for a, b, s in r),
        "bad back substitution",
    )
    return result


def compute(data, closed, require_gap=False):
    d = data["dimension"]
    regions = [
        [(tuple(row[:-1]), row[-1], not closed) for row in group] for group in data["regions"]
    ]
    require(len(regions) == 6 and all(regions), "invalid region count")
    require(
        all(
            len(a) == d and any(a) and all(type(k) is int for k in a + (b,))
            for r in regions
            for a, b, s in r
        ),
        "invalid coefficients",
    )

    def inside(x, i, gap=False):
        return all(
            dot(a, x) < b if s and not gap else dot(a, x) <= b for a, b, s in regions[i]
        )

    def avoid(constraints, inactive):
        x = point(constraints, d)
        if x is None:
            return None
        # Only split on a region that currently contains this point. Every
        # point outside it satisfies at least one complementary inequality.
        for i in inactive:
            if inside(x, i, require_gap):
                more = [k for k in inactive if k != i]
                for a, b, s in regions[i]:
                    cut = (tuple(-q for q in a), -b, require_gap or not s)
                    y = avoid(constraints + [cut], more)
                    if y is not None:
                        return y
                return None
        return x

    result = {}
    for mask in range(64):
        active = [i for i in range(6) if mask >> i & 1]
        inactive = sorted(set(range(6)) - set(active), key=lambda i: len(regions[i]))
        pt = avoid([r for i in active for r in regions[i]], inactive)
        if pt is not None:
            actual = sum(1 << j for j in range(6) if inside(pt, j))
            require(actual == mask, "witness mismatch")
            if require_gap:
                require(all(not inside(pt, j, True) for j in inactive), "inactive boundary")
            result[mask] = pt
    return result


def masks(words):
    return sorted(sum(1 << (int(c) - 1) for c in w if c != "∅") for w in words)


def label(m):
    return "".join(str(i + 1) for i in range(6) if m >> i & 1) or "∅"


def run():
    from verify import modes

    root = Path(__file__).resolve().parent
    inputs = json.loads((root / "inputs.json").read_text())
    rows = []
    for r in inputs:
        for mode in modes(r):
            w = compute(r, mode == "closed", mode == "strict")
            require(sorted(w) == masks(r["words"]), "mismatch " + r["case"] + " " + mode)
            for m, pt in sorted(w.items()):
                rows.append(
                    [r["case"], r["identifier"], mode, label(m), " ".join(map(str, pt))]
                )
    if "--write-witnesses" in sys.argv:
        with open(root / "witnesses.csv", "w", encoding="utf-8", newline="") as f:
            w = csv.writer(f)
            w.writerow(["case", "source", "convention", "word", "coordinates"])
            w.writerows(rows)
    print(len(inputs), "drawings,", len(rows), "witnesses.")


if __name__ == "__main__":
    run()

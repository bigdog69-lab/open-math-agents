#!/usr/bin/env python3
"""Solve the aligned two-layer contact problem and optionally emit a packing.

Only first-layer unit contacts and contacts between layers are counted.
The directions, charging convention and boundary cases match the accompanying
Lean proof. Python 3.10 or later. No floating point is used except XYZ output.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass, asdict
from math import isqrt, sqrt
import json
from pathlib import Path

Site = tuple[int, int]


@dataclass(frozen=True)
class Certificate:
    p: int
    q: int
    score: int
    m: int
    test_line_count: int
    f: int
    g: int


def lines(p: int) -> int:
    return isqrt(12*p - 4) + 1 if p else 0


def parameters(p: int, q: int, t: int) -> Certificate | None:
    """The two tests, then a constructive choice of the two loss budgets."""
    if p < 1 or q < 0 or t < 0:
        raise ValueError("p must be positive and q and t must be nonnegative")
    m = lines(p)
    bound = min(3*p + 3*q - t, 6*p - t, (9*p + 3*q - 2*t)//3)
    if m > bound:
        return None
    offset = min(8*p + 4*q + 2, 10*p + 2*q) - (2*t + 1)
    peak = max(m, min(bound, (9*offset + 13)//26))
    for k in [m, peak]:
        if 12*p + 3*max(0, 3*k-offset)**2 > k*k + 3:
            continue
        upper_f = 4*p + 2*q - t - k
        upper_g = 5*p + q - t - k
        f = max(k-upper_g, min(k//2, upper_f))
        g = k-f
        # Tightening to the realizable range cannot reduce capacity below p.
        if g > 2*f:
            g = 2*f
        elif f > 2*g - 3:
            f = 2*g - 3
        assert f >= 1 and g >= 2 and g <= 2*f and f+3 <= 2*g
        assert 6*p + f*f + g*g + 3*f <= 4*f*g + 3*g
        assert t+f+g <= min(3*p + 3*q, 6*p, 4*p + 2*q - f, 5*p + q - g)
        return Certificate(p, q, t, m, k, f, g)
    return None


def solve(p: int, q: int) -> Certificate:
    """Logarithmically many arithmetic tests, with no site enumeration."""
    if p < 1 or q < 0:
        raise ValueError("p must be positive and q must be nonnegative")
    lo, hi = 0, 3*p + 3*min(p, q) - lines(p) + 1
    while lo + 1 < hi:
        mid = (lo + hi)//2
        if parameters(p, q, mid) is None:
            hi = mid
        else:
            lo = mid
    cert = parameters(p, q, lo)
    assert cert is not None and parameters(p, q, hi) is None
    return cert


def packing(c: Certificate) -> tuple[set[Site], set[Site]]:
    """Return two triangular lattice patches. Second coordinates index holes."""
    f, g = c.f, c.g
    a, b = (f+g+1)//3, (f+g+2)//3
    d, e = a+b-g, a+b-f-1
    crop = [(x, y) for x in range(a) for y in range(b)
            if d <= x+y <= a+b-e-2]
    # Removing the largest linear functional value loses at most one full
    # anchor and removes at least one site from the support.
    crop.sort(key=lambda s: (2*s[0]+s[1], s))
    lower = set(crop[:c.p])
    assert len(lower) == c.p
    valence: Counter[Site] = Counter()
    for x, y in lower:
        valence.update([(x, y), (x-1, y), (x, y-1)])
    assert sum(z == 3 for z in valence.values()) + f >= c.p
    assert len(valence) <= c.p + g
    order = sorted(valence, key=lambda s: (-valence[s], s))
    upper = set(order[:c.q])
    upper.update((a+i, 0) for i in range(c.q-len(upper)))
    assert len(upper) == c.q
    internal = sum((x+i, y+j) in lower for x, y in lower
                   for i, j in [(1, 0), (0, 1), (1, -1)])
    assert internal + sum(valence[s] for s in upper) >= c.score
    return lower, upper


def embedded(lower: set[Site], upper: set[Site]):
    """Exact (X,Y,Z) represents (X/6, sqrt(3)*Y/6, sqrt(2/3)*Z)."""
    for z, patch in enumerate((lower, upper)):
        for x, y in sorted(patch):
            yield 6*x+3*y+3*z, 3*y+z, z


def xyz(path: Path, c: Certificate, lower: set[Site], upper: set[Site]):
    with path.open("w", encoding="ascii") as out:
        print(c.p+c.q, file=out)
        print("Unit diameter, generic sites. First", c.p, "sites in layer A.",
              "A-A plus A-B contacts", c.score, file=out)
        for x, y, z in embedded(lower, upper):
            print(f"X {x/6:.12f} {sqrt(3)*y/6:.12f} {sqrt(2/3)*z:.12f}", file=out)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("p", type=int, help="number of sites in the first layer, at least 1")
    cli.add_argument("q", type=int, help="number of sites in the second layer, at least 0")
    cli.add_argument("--xyz", type=Path, help="write Cartesian coordinates with generic atom name X")
    cli.add_argument("--sites", action="store_true", help="include lattice coordinates in JSON")
    args = cli.parse_args()
    if args.p < 1 or args.q < 0:
        cli.error("p must be positive and q must be nonnegative")
    cert = solve(args.p, args.q)
    result = asdict(cert)
    if args.xyz or args.sites:
        low, high = packing(cert)
        if args.sites:
            result.update(A=sorted(low), B=sorted(high))
        if args.xyz:
            xyz(args.xyz, cert, low, high)
    print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()


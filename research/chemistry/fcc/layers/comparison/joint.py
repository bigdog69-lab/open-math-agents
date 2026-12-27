#!/usr/bin/env python3
"""Test two separate contact goals for a pair of layers, using integer arithmetic.

For feasible targets optionally construct exact site indices and a generic XYZ
visualization. Requires Python 3.10+ and layers.py in the parent directory.
"""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from layers import Certificate, lines, packing, xyz, embedded


def joint(p: int, q: int, e: int, r: int) -> Certificate | None:
    """At least e contacts inside the lower layer, and r between layers."""
    if p < 1 or min(q, e, r) < 0:
        raise ValueError("p must be positive, and q, e and r must be nonnegative.")
    if r > 3 * min(p, q):
        return None
    f, g = p + 2*q - r, 2*p + q - r
    # Every attainable request has tightened losses i,j with j <= 2*i
    # and i+3 <= 2*j. Hence i+j cannot exceed any of these four bounds.
    k = min(3*p-e, f+g, 3*f, 3*g-3)
    if k < 3:
        return None
    i = max(k-g, min(k//2, f))
    j = k-i
    if 6*p + i*i + j*j + 3*i > 4*i*j + 3*j:
        return None
    if j > 2*i:
        j = 2*i
    if i > 2*j - 3:
        i = 2*j - 3
    assert i+j <= 3*p-e and i <= f and j <= g
    assert j <= 2*i and i+3 <= 2*j
    assert 6*p+i*i+j*j+3*i <= 4*i*j+3*j
    return Certificate(p, q, e+r, lines(p), k, i, j)


def verify(c: Certificate, e: int, r: int):
    """Construct and verify all squared distances from integer coordinates."""
    a, b = packing(c)
    coord = list(embedded(a, b))
    lower = cross = 0
    for i, (x, y, z) in enumerate(coord):
        for j in range(i):
            u, v, w = coord[j]
            ds = (x-u)**2 + 3*(y-v)**2 + 24*(z-w)**2
            if ds < 36:
                raise ArithmeticError("separation violated")
            if ds == 36:
                lower += (w == z == 0)
                cross += (w != z)
    if len(a) != c.p or len(b) != c.q or lower < e or cross < r:
        raise ArithmeticError("the constructed pair missed a target")
    return a, b, lower, cross


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for var, title in [('p','lower size'), ('q','upper size'),
                       ('e','required lower contacts'), ('r','required cross contacts')]:
        parser.add_argument(var, type=int, help=title)
    parser.add_argument('--sites', action='store_true', help='emit the lattice indices')
    parser.add_argument('--xyz', type=Path, help='write generic Cartesian sites to a new file')
    parser.add_argument('--verify', action='store_true', help='check every squared distance')
    a = parser.parse_args()
    if a.p <= 0 or min(a.q, a.e, a.r) < 0:
        parser.error("p must be positive, and q, e and r must be nonnegative.")
    c = joint(a.p, a.q, a.e, a.r)
    result = dict(p=a.p, q=a.q, required_inside=a.e, required_cross=a.r, feasible=c is not None)
    if c:
        result.update(i=c.f, j=c.g)
        if a.sites or a.xyz or a.verify:
            lower, upper, e, r = verify(c, a.e, a.r)
            result.update(actual_inside=e, actual_cross=r)
            if a.sites:
                result.update(A=sorted(lower), B=sorted(upper))
            if a.xyz:
                if a.xyz.exists():
                    parser.error("Output exists. Choose an unused path.")
                actual = Certificate(c.p, c.q, e+r, c.m, c.test_line_count, c.f, c.g)
                xyz(a.xyz, actual, lower, upper)
    print(json.dumps(result,separators=(',',':')))


if __name__ == "__main__":
    main()


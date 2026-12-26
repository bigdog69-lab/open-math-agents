"""Positive controls for the radial contraction and the graph filters.

Run after replay.py, naming its work directory as the only argument.
The ten-site arrangement has two degree-five points. The original
proof run searches for nineteen edges there. Here the same filters
must preserve a graph with eighteen edges isomorphic to the example.
"""

import sys
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations

import count
from examples import fans, dot
from shells import require, add, joined, iso, admissible, gram_test, template
from grid import table


def test(work):
    p = fans()
    g = [0] * 12
    for i, j in combinations(range(10), 2):
        if dot(p[i], p[j]) == F(1, 2):
            add(g, i, j)
    # Labelling from one surviving degree-five box. Label 11 is the marked point.
    h = [138, 397, 2074, 7, 2084, 2128, 2336, 259, 2242, 0, 0, 372]
    require(iso(g, h))
    require(count.small(h) and admissible(h) and gram_test(h))
    count.N = table()
    count.grid = count.read(work / "grid.txt")
    count.nodes = 0
    box, d = list(count.profiles(work / "9.txt", 9))[16]
    require(all(joined(h, i, 11) == (a >= 442) for i, (a, b) in enumerate(box)))
    possible = set(count.possible(count.N, box, d))
    require(all((i, j) in possible for i, j in combinations(range(9), 2) if joined(h, i, j)))
    require(not count.exclude(box, d, h))
    print("Ten-site positive control passed, nodes", count.nodes)
    for t in (0, 1):
        a = template(t)
        require(admissible(a) and gram_test(a))
    print("Both twelve-site controls passed.")


if __name__ == "__main__":
    test(Path(sys.argv[1]))

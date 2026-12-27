"""Regression tests for sweep.py. Run with Python 3.10 or later."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
from pathlib import Path
import json
import unittest

import sweep as sw


def direct(a, b, c, d):
    """Independent closed segment test using oriented triangles and boxes."""
    def change(x, y, z):
        return (y[0]-x[0])*(z[1]-x[1]) - (y[1]-x[1])*(z[0]-x[0])
    for k in (0, 1):
        if max(min(a[k], b[k]), min(c[k], d[k])) > min(max(a[k], b[k]), max(c[k], d[k])):
            return False
    return (change(a, b, c) * change(a, b, d) <= 0 and
            change(c, d, a) * change(c, d, b) <= 0)


def row(*v):
    return tuple(map(F, v))


class Verification(unittest.TestCase):
    def test_planar_intersections(self):
        grid = list(product(map(F, range(3)), repeat=2))
        for sequence in product(grid, repeat=4):
            z = next(sw.vertices(sw.params(sequence, 0, 2)), None)
            self.assertEqual(z is not None, direct(*sequence))
            if z is not None:
                self.assertEqual(sw.point(sequence, 0, z[0]), sw.point(sequence, 2, z[1]))

    def test_projection_of_rank_zero(self):
        zero = row(0, 0, 0)
        # Strict reversal occurs only inside the square, not at any corner.
        a = sw.reversal([zero, zero, row(1, 0, 0), row(1, 0, -1)])
        self.assertIsNotNone(a)
        self.assertEqual(a[0], F(1, 2))
        self.assertEqual(a[2], F(1, 2))
        self.assertIsNone(sw.reversal([zero, zero, zero, row(-1, 2, 0)]))

    def test_projection_of_rank_one(self):
        for y in (row(2, -2, 0), row(0, 0, 0)):
            a = sw.reversal([row(1, -1, 0), y, row(1, 0, 0), row(0, 1, -1)])
            self.assertEqual(a, (F(1, 2),) * 3)
        self.assertIsNone(sw.reversal([row(1, -1, 0), row(1, -1, 1),
                                       row(1, 0, 0), row(0, 1, -1)]))

    def test_projection_of_rank_two(self):
        self.assertEqual(sw.reversal([row(1, 0, 0), row(0, 1, -1),
                                      row(0, 0, -3), row(0, 0, 7)]),
                         (0, 1, F(3, 10)))
        self.assertIsNone(sw.reversal([row(1, 0, 0), row(0, 1, -1),
                                       row(0, 0, -3), row(0, 0, 0)]))

    def test_family(self):
        n = 0
        for b, a in combinations(range(1, 14), 2):
            if gcd(a, b) != 1:
                continue
            c, s = F(a*a-b*b, a*a+b*b), F(2*a*b, a*a+b*b)
            for k in [F(1000001, 1000000), F(11, 5), F(3001)]:
                data = sw.octagon(s, c, k)
                self.assertEqual(sw.check(data), dict(status="joined", vertices=8, pairs=20))
                n += 1
        self.assertEqual(n, 171)

    def test_examples(self):
        for name, data in [("octagon", sw.octagon()), ("stepped", sw.stepped(True)),
                           ("safe", sw.stepped(False))]:
            saved = json.loads(Path(__file__).with_name(name+".json").read_text())
            self.assertEqual(sw.decode(saved), sw.decode(data))
        bad, good = sw.stepped(True), sw.stepped(False)
        self.assertEqual(sw.decode(bad)[3:], sw.decode(good)[3:])
        self.assertEqual(sw.check(bad), dict(status="collision", edges=[0, 8],
                                             fractions=[0, F(2, 3)], time=F(1, 2)))
        self.assertEqual(sw.check(good), dict(status="joined", vertices=12, pairs=54))
        # These two labeled polygons are not congruent.
        self.assertNotEqual((bad["start"][2][1]-4)**2, (bad["end"][2][1]-4)**2)

    def test_invalid(self):
        for case in (0.5, True, "1/0"):
            d = sw.octagon()
            d["A"][0] = case
            with self.assertRaises((ValueError, ZeroDivisionError)):
                sw.check(d)
        for key, value in (("A", [0, 0]), ("B", [-1, 1])):
            with self.assertRaises(ValueError):
                sw.check(dict(sw.octagon(), **{key: value}))
        d = sw.stepped(True)
        d["marks"][1][0] += 1
        with self.assertRaisesRegex(ValueError, "disagree"):
            sw.check(d)
        d = sw.octagon()
        d["end"][1][1] += 1
        with self.assertRaisesRegex(ValueError, "unequal"):
            sw.check(d)
        d = sw.octagon()
        d["A"] = [1, 2]
        with self.assertRaisesRegex(ValueError, "midpoint"):
            sw.check(d)

    def test_crossed_endpoint(self):
        v = [(0, 0), (3, 0), (3, 2), (1, 2), (1, -1), (4, -1), (4, 3), (0, 3)]
        with self.assertRaisesRegex(ValueError, "intersect"):
            sw.check(dict(A=[1, 0], B=[0, 1], start=v, end=v))


if __name__ == "__main__":
    unittest.main(verbosity=2)

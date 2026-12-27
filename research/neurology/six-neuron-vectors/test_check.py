"""Small controls for exact strict, weak and union-complement tests."""

import unittest
from fractions import Fraction as Q
from check import point, compute


class TestElimination(unittest.TestCase):
    def test_equal_endpoints(self):
        for left in (True, False):
            for right in (True, False):
                v = point([((-2,), -1, left), ((6,), 3, right)], 1)
                self.assertEqual(v, None if left or right else (Q(1, 2),))

    def test_unbounded(self):
        x, y = point([((1, 2), 1, True), ((-1, 0), -3, False)], 2)
        self.assertGreaterEqual(x, 3)
        self.assertLess(x + 2 * y, 1)

    def test_three_dimensions(self):
        eq = [
            ((1, -1, 0), 0, False),
            ((-1, 1, 0), 0, False),
            ((0, 1, -1), 0, False),
            ((0, -1, 1), 0, False),
        ]
        self.assertIsNone(point(eq + [((1, 0, -1), 0, True)], 3))
        self.assertIsNotNone(point(eq + [((1, 0, -1), 0, False)], 3))

    def test_thin_band(self):
        # These endpoints differ by less than one unit in the last place at 1.
        b = 10**25
        (x,) = point([((-1,), -1, True), ((b,), b + 1, True)], 1)
        self.assertLess(1, x)
        self.assertLess(x, Q(b + 1, b))

    def test_region_boundary(self):
        # Three copies of each interval. The shared endpoint changes
        # membership from no active regions to all six.
        sample = dict(dimension=1, regions=[[[-1, 0], [1, 1]]] * 3 + [[[-1, -1], [1, 2]]] * 3)
        self.assertEqual(set(compute(sample, False)), {0, 7, 56})
        self.assertEqual(set(compute(sample, True)), {0, 7, 56, 63})

    def test_union_cover(self):
        # The first region lies in the union of the next two, in neither alone.
        data = dict(
            dimension=1,
            regions=[[[-1, 0], [1, 10]], [[-1, 1], [1, 6]], [[-1, -4], [1, 11]]]
            + [[[-1, -15], [1, 18]]] * 3,
        )
        for flag in (False, True):
            self.assertEqual(set(compute(data, flag)), {0, 2, 3, 4, 5, 7, 56})

    def test_disjoint_slanted_cuts(self):
        self.assertIsNone(point([((1, 2), 1, False), ((-2, -4), -2, True)], 2))


if __name__ == "__main__":
    unittest.main()

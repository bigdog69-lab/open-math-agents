"""Negative controls for the independent verifier. Run even with python -O."""

import unittest
from verify import check_tree, check_point
from verify_bounds import check_lower, check_map, read


class NegativeControls(unittest.TestCase):
    def test_open_vs_closed(self):
        # x<0 and -x<0 are inconsistent. The closed pair has x=0.
        g = [[[1, 0]], [[-1, 0]]]
        cert = [0, 0, 1, 1, 1]
        self.assertEqual(check_tree(g, "open", 3, cert), 1)
        self.assertRaises(ValueError, check_tree, g, "closed", 3, cert)
        check_point(g, "closed", 3, "0")
        self.assertRaises(ValueError, check_point, g, "open", 3, "0")
        check_point(g, "open", 0, "0")
        self.assertRaises(ValueError, check_point, g, "strict", 0, "0")

    def test_branches(self):
        # Region 1 lies in region 2, which has two defining half-spaces.
        g = [[[1, 1], [-1, 1]], [[1, 2], [-1, 2]]]
        a, b = [0, 0, 1, 2, 1], [0, 1, 1, 3, 1]
        self.assertEqual(check_tree(g, "open", 1, [2, a, b]), 2)
        for bad in [
            [2, a],
            [2, b, a],
            [1, a, b],
            a,
            [2, [2, a, b], b],
            [2, [0, 0, 1, 2, 2], b],
            [2, [0, 0, 1, 2, 0], b],
            [2, [0, 0, -1, 2, -1], b],
        ]:
            with self.subTest(bad=bad):
                self.assertRaises(ValueError, check_tree, g, "open", 1, bad)

    def test_geometry_hypotheses(self):
        data = read("bounds.json")
        for rule in ["helly", "sunflower", "cycle", "hull", "rim"]:
            q = next(row for row in data if row["rule"] == rule)
            check_lower(q)
            altered = dict(q, certificate=["1"] * len(q["certificate"]))
            self.assertRaises(ValueError, check_lower, altered)

    def test_slice(self):
        data = read("starting.json")
        q = next(row for row in data if "map" in row)
        parent = next(
            row
            for row in read("ancestors.json")
            if row["case"] == q["case"] and row["identifier"] == q["base"]
        )
        check_map(q, parent)
        q["regions"][0][0][-1] += 1
        self.assertRaises(ValueError, check_map, q, parent)


if __name__ == "__main__":
    unittest.main()

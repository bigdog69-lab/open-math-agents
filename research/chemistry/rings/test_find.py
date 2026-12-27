"""End-to-end and independent checks on exact geometry, including collinearities."""
from itertools import product
from pathlib import Path
import json
import unittest

from find import (ONE, I, F, R, conj, corner_maps, directions, div,
                  independent_marks, neg, prod, root, search, sub, unit_root)
from sweep import check, endpoints, octagon, vector
from route import components, requires, solve, state


def example(name):
    data = json.loads(Path(__file__).with_name(name+".json").read_text())
    return [[vector(x, 2) for x in data[key]] for key in ("start", "end")]


def direct(v, w):
    return dict(start=v, end=w)


class Recognition(unittest.TestCase):
    def test_quadratic_field(self):
        r = root(F(2))
        self.assertTrue(isinstance(r, R))
        self.assertLess(1, r)
        self.assertGreater(2, r)
        self.assertEqual((r+1)*(r-1), 1)
        self.assertEqual(1/(r-1), r+1)
        a, b = 1, 1
        for _ in range(60):
            self.assertEqual(a < b*r, a*a < 2*b*b)
            self.assertEqual(b*r < a, 2*b*b < a*a)
            a, b = a+2*b, a+b
        self.assertEqual(root(F(81, 25)), F(9, 5))

    def test_frames(self):
        u = (F(3, 5), F(4, 5))
        zs = [ONE, I, neg(ONE), neg(I), u, conj(u), neg(u), neg(conj(u))]
        for z in zs:
            self.assertEqual(prod(unit_root(z), unit_root(z)), z)
        for r, s, t in product(zs[1:], zs, zs):
            result = list(directions(r, s, t))
            self.assertEqual(bool(result), r != neg(ONE) or t != neg(s))

    def test_algebraic_input_frame(self):
        def points(p):
            return [(1, 0), (0, 0), (0, 1), (p, 1), (2*p, 2),
                    (2*(p+1), 2*(1-p)), (2, -2*p), (1, -p)]
        ans = search(direct(points(1), points(-1)), True)
        self.assertEqual((ans["tested"], ans["joined"]), (16, 16))
        self.assertTrue(any(isinstance(a, R) and a.b for a in ans["certificate"]["A"]))

    def test_rigid_changes(self):
        v, w = example("octagon")
        for c in (False, True):
            for z in (ONE, I, (F(-5, 13), F(12, 13))):
                u = [sub(prod(z, conj(y) if c else y), (3, -7)) for y in w]
                d = search(direct(v, u), True)
                self.assertEqual((d["tested"], d["joined"]), (16, 16))
                self.assertEqual(check(d["certificate"])["status"], "joined")

    def test_straight_subdivision(self):
        data = octagon()
        for name in ("start", "end"):
            data[name].insert(1, [F(2, 5), 0])
        self.assertEqual(search(data)["status"], "joined")

    def test_two_opposite_pairs(self):
        v, w = example("alternating")
        d = search(direct(v, w))
        self.assertEqual(d["reason"], "two opposite pairs")
        self.assertEqual(set(d["rotations"]), {ONE, neg(ONE)})
        self.assertEqual(set(d["reflections"]), {ONE, neg(ONE)})

    def test_forced_contacts(self):
        v, w = example("paired")
        roots = []
        for flip in (False, True):
            end = [conj(x) for x in w] if flip else w
            rots, refs = corner_maps(v, end)
            for base in rots:
                z = [div(x, base) for x in end]
                r = div(next(x for x in rots if x != base), base)
                for i in (0, 1):
                    s, t = div(refs[i], base), div(refs[1-i], base)
                    for A, B in directions(r, s, t):
                        marks = independent_marks(A, B, v, z)
                        hits = []
                        # No general segment test here. Compare specific vertices directly.
                        for j, k in [(5, 9), (18, 14)]:
                            x, y, p, q = sub(marks[j], marks[k])
                            if x == y == 0 and p*q < 0:
                                hits.append((j, k, p/(p-q)))
                        self.assertEqual(len(hits), 1)
                        roots.extend(hits)
        self.assertCountEqual(roots, [(5, 9, F(1, 3)), (5, 9, F(2, 3)),
                                      (18, 14, F(1, 3)), (18, 14, F(2, 3))]*4)
        d = search(direct(v, w))
        self.assertEqual((d["tested"], d["joined"]), (16, 0))

    def test_closed_sets(self):
        for name, expected in [("paired", 5), ("alternating", 2)]:
            v, w = example(name)
            out = requires(v, w)
            groups = components(v, w, out)
            self.assertEqual(len(groups), expected)
            for choices in product([0, 1], repeat=len(groups)):
                selected = set().union(*(g for g, c in zip(groups, choices) if c))
                y = state(v, w, selected)
                feasible = all(out[i] <= selected for i in selected)
                if feasible:
                    endpoints(v, y)
                else:
                    with self.assertRaises(ValueError):
                        endpoints(v, y)

    def test_blind_routes(self):
        for name, fallback in [("paired", 5), ("alternating", 2)]:
            v, w = example(name)
            d = solve(direct(v, w))
            self.assertEqual(d["status"], "joined")
            self.assertEqual(len(d["legs"]), 2)
            for leg in d["legs"]:
                self.assertEqual(check(leg["certificate"])["status"], "joined")
            e = solve(direct(v, w), budget=0)
            self.assertEqual(len(e["legs"]), fallback)


if __name__ == "__main__":
    unittest.main(verbosity=2)

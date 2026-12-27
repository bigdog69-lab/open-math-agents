"""Controls for closed-only drawings and obstructions."""

from copy import deepcopy
from unittest import TestCase, main
from verify_bounds import read, check_closed, check_lean, ROOT, ancestor
from verify import check_point, modes


class TestExtra(TestCase):
    def test_covers(self):
        rows = [q for q in read("bounds.json") if q["closed_rule"] == "cover"]
        self.assertEqual(len(rows), 6)
        for q in rows:
            check_closed(q)
            changed = deepcopy(q)
            changed["closed_certificate"][1] = q["closed_certificate"][0]
            self.assertRaises(ValueError, check_closed, changed)
            # Adding a word containing all labels destroys the missing triple.
            self.assertRaises(ValueError, check_closed, dict(q, words=q["words"] + ["123456"]))

    def test_second_union(self):
        q = next(r for r in read("bounds.json") if r["closed_rule"] == "two unions")
        check_closed(q)
        for word in ["4", "6", "456", "13456"]:
            self.assertRaises(ValueError, check_closed, dict(q, words=q["words"] + [word]))

    def test_input_drift(self):
        q = read("bounds.json")
        source = (ROOT / "ClosedCode.lean").read_text()
        check_lean(q, source)
        self.assertRaises(ValueError, check_lean, q, source.replace("codeB27", "codeB28"))

    def test_translated_normal(self):
        pool = {(x["case"], x["identifier"]): x for x in read("ancestors.json")}
        q = next(x for x in read("starting.json") if x["identifier"].startswith("ND-"))
        ancestor(q, pool, set())
        r = q["regions"][0][0]
        r[0:2] = [701, 1901]
        self.assertRaises(ValueError, ancestor, q, pool, set())

    def test_collapsed_regions(self):
        s = next(x for x in read("inputs.json") if x["kind"] == "closed")
        self.assertEqual(modes(s), ("closed",))
        # In this planar model only neuron 1 covers the point (1,3).
        self.assertEqual(s["case"], "A.1 (1)")
        check_point(s["regions"], "closed", 1, "1 3")
        self.assertRaises(ValueError, check_point, s["regions"], "open", 1, "1 3")


if __name__ == "__main__":
    main()

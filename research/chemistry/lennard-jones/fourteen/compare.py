"""Check that the explicit literals in Order14.lean match parameters.txt.

This is a transcription audit. It does not interpret Lean or prove
equivalence of the analytic expressions.
"""

import json
import re
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python assertions")

directory = Path(__file__).parent
data = json.loads((directory / "parameters.txt").read_text())
source = (directory / "Order14.lean").read_text()


def extract(start, end):
    return source.split(start, 1)[1].split(end, 1)[0]


def columns(block):
    return [json.loads(s) for s in re.findall(r"\[[\s,\d-]+\]", block)]


assert data["denominator"] == 10**9
assert "def L : ℝ := 4784/100" in source
assert "def b : ℝ := 57144/10^6" in source
assert f"def k : ℝ := {data['k']}/10^9" in source
assert f"def β : ℝ := {data['beta']}/10^9" in source
points = columns(extract("theorem trial14 ", "(by unfold LJTrials.certificate"))
assert len(points) == 3 and all(len(row) == 14 for row in points)
assert [[n - 10000 for n in p] for p in zip(*points, strict=True)] == data["points"]

assert columns(extract("let abscissas : List ℝ", "sweep (8*|v|)")) == [
    data["heights"][1:]
]
assert columns(extract("def charge : ℝ → ℝ", "def term1 ")) == [data["u"]]
ramps = extract("def profile (v : ℝ)", "set_option maxHeartbeats")
terms = [
    (int(l), int(r), int(x))
    for x, l, r in re.findall(r"(\d+) \* ramp (\d+) (\d+) v", ramps)
]
assert ramps.count("ramp") == len(terms) and "/ 10^9" in ramps
assert {x for l, r, _ in terms for x in (l, r)} <= set(data["heights"])
assert all(l < r for l, r, _ in terms)
for h, a in zip(data["heights"], data["a"], strict=True):
    assert sum(c * min(1, max(0, Fraction(h - l, r - l))) for l, r, c in terms) == a

flat = [(s, row) for s in data["spherical"] + data["polar"] for row in s["rows"]]
assert len(flat) == 28
for i, (spec, row) in enumerate(flat, 1):
    block = extract(f"def term{i} : Valid :=", "\n\n")
    header = block.strip().splitlines()[0]
    args = [Fraction(x) for x in re.findall(r"\((\d+/\d+)\)", header)]
    keys = ["frequency"]
    if "fraction" in spec:
        assert header.startswith("polarRow ")
        keys += ["fraction", "decay"]
    else:
        assert header.startswith("sphereRow ")
    assert args == [Fraction(spec[key]) for key in keys]
    assert [int(h) for h in re.findall(r"\((-?\d+)/10\^9\)", header)] == row["anchor"]
    assert [list(v) for v in zip(*columns(block), strict=True)] == row["values"]
names = extract("def packet : Valid", "theorem packet_good")
assert [int(x) for x in re.findall(r"term(\d+)", names)] == [*range(2, 29), 1]
print(
    "Lean literals agree for 14 positions, both profiles, constants and 28 kernel rows."
)

"""Optional second check with z3-solver. No code or imports from check.py."""

from pathlib import Path
from fractions import Fraction
import csv
import json
import z3

root = Path(__file__).resolve().parent
with (root / "witnesses.csv").open(encoding="utf-8", newline="") as f:
    rows = list(csv.DictReader(f))
examples = {
    (r["case"], r["source"], r["convention"], r["word"]): [
        Fraction(x) for x in r["coordinates"].split()
    ]
    for r in rows
}
if len(examples) != len(rows):
    raise ValueError("duplicate key in witness table")


def expression(terms, p):
    *q, b = terms
    return sum(a * x for a, x in zip(q, p, strict=True)) - b


def check(d):
    label = (d["case"], d["identifier"])
    variables = [z3.Real("x" + str(i)) for i in range(d["dimension"])]
    forms = [[expression(h, variables) for h in reg] for reg in d["regions"]]
    s = z3.SolverFor("QF_LRA")
    positives = 0
    for mode in ["open", "closed", "strict"] if d["kind"] == "both" else [d["kind"]]:
        for m in range(64):
            s.push()
            word = ""
            for i, cell in enumerate(forms):
                if m & (1 << i):
                    word += str(i + 1)
                    s.add(*[v <= 0 if mode == "closed" else v < 0 for v in cell])
                else:
                    s.add(z3.Or(*[v >= 0 if mode == "open" else v > 0 for v in cell]))
            key = label + (mode, word or "∅")
            x = examples.pop(key, None)
            result = s.check()
            if result != (z3.sat if x is not None else z3.unsat):
                raise ValueError((key, "solver disagrees", result))
            s.pop()
            if x is None:
                continue
            positives += 1
            for i, reg in enumerate(d["regions"]):
                worst = max(expression(h, x) for h in reg)
                if m & (1 << i):
                    ok = worst <= 0 if mode == "closed" else worst < 0
                else:
                    ok = worst >= 0 if mode == "open" else worst > 0
                if not ok:
                    raise ValueError((key, "point failed", i + 1))
    return positives


if __name__ == "__main__":
    data = json.loads((root / "inputs.json").read_text(encoding="utf-8"))
    feasible = sum(check(r) for r in data)
    if examples:
        raise ValueError("unexpected witnesses")
    print(
        "All",
        sum(192 if d["kind"] == "both" else 64 for d in data),
        "tests agree. Verified",
        feasible,
        "exact rational points.",
    )

"""Independent, solver-free checker for supplied points and exclusions.

Every index in the tree of exclusions refers to an inequality of inputs.json.
No elimination algorithm, imported project code or expected totals are needed.
"""

from collections import Counter
from fractions import Fraction
from pathlib import Path
import csv
import json

MODES = ("open", "closed", "strict")


def modes(row):
    return {"open": ("open",), "closed": ("closed",), "both": MODES}[row["kind"]]


def need(condition, message):
    if not condition:
        raise ValueError(message)


def word(mask):
    return "".join(str(i + 1) for i in range(6) if mask & 1 << i) or "∅"


def check_point(groups, mode, mask, text):
    point = tuple(map(Fraction, text.split()))
    for i, region in enumerate(groups):
        diffs = [
            sum(c * x for c, x in zip(v[:-1], point, strict=True)) - v[-1] for v in region
        ]
        if mask & 1 << i:
            need(
                max(diffs) <= 0 if mode == "closed" else max(diffs) < 0,
                "point misses active set",
            )
        else:
            need(
                max(diffs) >= 0 if mode == "open" else max(diffs) > 0, "point fails exclusion"
            )


def check_tree(groups, mode, mask, cert):
    """A split enumerates a whole disjunction. A leaf refutes its conjunction."""
    d = len(groups[0][0]) - 1
    available = {}
    choices = {}
    idx = 0
    for i, region in enumerate(groups):
        if mask & 1 << i:
            for v in region:
                available[idx] = (v, mode != "closed")
                idx += 1
        else:
            complement = {}
            for v in region:
                complement[idx] = ([-x for x in v], mode != "open")
                idx += 1
            choices[i + 1] = complement

    def visit(node, rows, free):
        need(type(node) is list and node and type(node[0]) is int, "invalid node")
        split = node[0]
        if split:
            need(split in free, "illegal or repeated split")
            need(len(node) == 1 + len(choices[split]), "missing branch")
            return sum(
                visit(sub, rows | {k: r}, free - {split})
                for (k, r), sub in zip(choices[split].items(), node[1:], strict=True)
            )
        need(len(node) >= 3 and len(node) % 2 == 1, "invalid multiplier list")
        total = [0] * (d + 1)
        strict = False
        for k, c in zip(node[1::2], node[2::2], strict=True):
            need(type(k) is int and k in rows, "unavailable inequality")
            need(type(c) is int and c > 0, "nonpositive multiplier")
            v, s = rows[k]
            strict = strict or s
            total = [x + c * y for x, y in zip(total, v, strict=True)]
        need(not any(total[:-1]), "normal did not cancel")
        need(total[-1] < 0 or total[-1] == 0 and strict, "no contradiction")
        return 1

    return visit(cert, available, set(choices))


def audit(inputs, certificates, witnesses):
    points = {}
    for row in witnesses:
        k = tuple(row[f] for f in ["case", "source", "convention", "word"])
        need(k not in points, "duplicate point key")
        points[k] = row["coordinates"]
    tally = Counter()
    seen = set()
    words = {}
    for data, certs in zip(inputs, certificates, strict=True):
        key = data["case"], data["identifier"]
        need(key not in seen and key == (certs["case"], certs["source"]), "source mismatch")
        need(set(certs) == set(modes(data)) | {"case", "source"}, "unexpected proof record")
        seen.add(key)
        g = data["regions"]
        need(len(g) == 6 and all(g), "invalid region list")
        need(
            all(
                len(v) == data["dimension"] + 1
                and any(v[:-1])
                and all(type(e) is int for e in v)
                for group in g
                for v in group
            ),
            "invalid dimension or coefficient",
        )
        recovered = {}
        for mode in modes(data):
            cert = certs[mode]
            need(len(cert) == 64, "unreported subset")
            present = set()
            for m in range(64):
                k = key + (mode, word(m))
                if cert[m] is None:
                    need(k in points, "missing witness")
                    check_point(g, mode, m, points.pop(k))
                    present.add(m)
                    tally[mode] += 1
                else:
                    tally["leaves"] += check_tree(g, mode, m, cert[m])
                    tally["absent"] += 1
            recovered[mode] = present
        for mask_set in recovered.values():
            need(sorted(map(word, mask_set)) == sorted(data["words"]), "drawing code mismatch")
            need(all(any(m & 1 << i for m in mask_set) for i in range(6)), "empty region")
            need(words.setdefault(data["case"], mask_set) == mask_set, "inconsistent code")
        if data["kind"] == "both":
            tally["preserved"] += 1
    need(not points, "unused points")
    print(
        len(seen),
        "drawings for",
        len(words),
        "different codes,",
        tally["preserved"],
        "preserved.",
    )
    print(
        sum(tally[m] for m in MODES),
        "points,",
        tally["absent"],
        "exclusions,",
        tally["leaves"],
        "integer contradictions checked.",
    )
    return tally


if __name__ == "__main__":
    root = Path(__file__).resolve().parent

    def load(f):
        return json.loads((root / f).read_text(encoding="utf-8"))

    with (root / "witnesses.csv").open(encoding="utf-8", newline="") as file:
        audit(load("inputs.json"), load("exclusions.json"), csv.DictReader(file))

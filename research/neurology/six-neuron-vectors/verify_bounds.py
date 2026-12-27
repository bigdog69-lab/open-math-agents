"""Finite part of the dimension proof. Read dimension-vectors.pdf for the geometry.
Run with Python 3.10+. No packages or network access are required.
"""

import csv
import json
import math
from pathlib import Path
from collections import Counter
from itertools import combinations
from fractions import Fraction
from verify import audit, need

ROOT = Path(__file__).resolve().parent


def read(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


def table(name):
    with (ROOT / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def chars(s):
    need(
        s and all(x in "123456" for x in s) and s == "".join(sorted(set(s))),
        "invalid neuron list",
    )
    return frozenset(s)


def source_code(q):
    words = [chars(x) if x != "∅" else frozenset() for x in q["words"]]
    need(len(words) == len(set(words)) and frozenset() in words, "invalid code")
    need(set().union(*words) == set("123456"), "wrong labels")
    return frozenset(words)


def check_lower(q):
    W = source_code(q)
    cert = list(map(chars, q["certificate"]))
    d, rule = q["odim"], q["rule"]

    def trunk(label):
        return frozenset(w for w in W if label <= w)

    def sunflower(a, b, c):
        core = a & b
        need(core and a & c == core and b & c == core, "not a sunflower")
        return core

    if rule == "helly":
        need(d in (2, 3) and len(cert) == d + 1, "wrong Helly order")
        u = frozenset().union(*cert)
        need(all(len(c) == 1 for c in cert) and len(u) == d + 1, "duplicate neuron")
        need(not trunk(u) and all(trunk(u - x) for x in cert), "invalid minimal nonface")
    elif rule == "cycle":
        a, b, c, e = map(trunk, cert)
        need(d == 2 and a & b and b & c and c & e and e & a, "missing edge")
        need(not (a & c or b & e), "missing nonedge")
    elif rule == "sunflower":
        y, a, b, c = map(trunk, cert)
        core = sunflower(a, b, c)
        need(d == 3 and y & a and y & b and y & c and not y & core, "invalid transversal")
    elif rule == "hull":
        y, z, b, a, c = map(trunk, cert)
        core = sunflower(a, b, c)
        need(d == 3 and y & b and y & b == z & b and not y & core, "invalid hull trace")
        need((y | z) & a and (y | z) & c, "hull misses petal")
    elif rule == "rim":
        need(d is None and q["rim_id"] in q["source_ids"], "wrong rim reference")
        i, j, k, ell, m, p = cert
        need(i and all(k <= w for w in W if i | m <= w and not j <= w), "H1m")
        need(all(ell <= w for w in W if j | m <= w and not i <= w), "H2m")
        need(trunk(k | ell) and not trunk(k | ell | m), "H3 or H4")
        need(any(not j <= w for w in trunk(i | m | p)), "H5 prime")
        need(trunk(j | m | p) and trunk(i | j | m), "H6 or H7")
        need(not trunk(i | j | k | m | p), "FA")
    else:
        raise ValueError("unknown lower-bound method")


def check_map(q, source):
    """Substitute the recorded rational affine map into each original row."""
    transform = q["map"]
    d = q["dimension"]
    need(
        source["file"] == q["parent_file"] and source["sha256"] == q["parent_sha256"],
        "parent reference changed",
    )
    need(source["dimension"] == len(transform) > d, "wrong dimension for slice")
    need(
        all(
            len(r) == d + 2 and all(type(k) is int for k in r) and r[-1] > 0 for r in transform
        ),
        "bad map",
    )
    mat = [[Fraction(z, r[-1]) for z in r[:-1]] for r in transform]
    # Independent Gaussian elimination on the linear part.
    v = [r[:-1] for r in mat]
    for j in range(d):
        piv = next((row for row in v if row[j]), None)
        need(piv is not None, "slice loses rank")
        v = [[x - u[j] * y / piv[j] for x, y in zip(u, piv)] for u in v]
    for old, new in zip(source["regions"], q["regions"], strict=True):
        expected = set()
        for row in old:
            t = [
                sum(a * x[j] for a, x in zip(row[:-1], mat, strict=True)) for j in range(d + 1)
            ]
            t[-1] = row[-1] - t[-1]
            M = math.lcm(*(x.denominator for x in t))
            vec = [int(x * M) for x in t]
            need(any(vec[:-1]), "constant pullback")
            G = math.gcd(*vec)
            expected.add(tuple(i // G for i in vec))
        need(expected == set(map(tuple, new)), "affine substitution mismatch")


def check_closed(q):
    W = source_code(q)

    def trunk(s):
        return frozenset(w for w in W if s <= w)

    rule = q["closed_rule"]
    d = q["cdim"]
    strings = q["closed_certificate"]
    if rule in ("helly", "cycle"):
        check_lower(dict(q, odim=d, rule=rule, certificate=strings))
    elif rule == "cover":
        a, b, t, x1, x2, y = map(trunk, map(chars, strings))
        need(
            d is None and a & b and a & t and b & t and not a & b & t,
            "invalid closed obstruction",
        )
        need(a - b <= x1 | x2 and b - a <= y, "incomplete closed covers")
        need(not a & b & (x1 | x2) & y, "common limit not forbidden")
    elif rule == "two unions":
        a, b, c, e, t = map(trunk, map(chars, strings))
        core = a & b
        need(
            d == 3 and core and all(x & y == core for x, y in combinations([a, b, c, e], 2)),
            "pairwise intersections disagree",
        )
        need(a - core and b - core and c - core, "missing exclusive points")
        need(
            a | b == trunk(chars("4")) and b | c == trunk(chars("6")), "missing convex unions"
        )
        need(t & a and t & c and t & e and not t & core, "invalid transversal")
    else:
        raise ValueError("unknown closed lower bound")


def check_lean(bounds, source):
    """Read back the six literal Lean targets and the role labels."""
    import re

    def lean(s):
        return "∅" if s == "∅" else "{" + ",".join(str(int(i) - 1) for i in s) + "}"

    seen = set()
    for q in bounds:
        if q["closed_rule"] != "cover":
            continue
        name = re.sub(r"[. ()]", "", q["case"])
        need(name not in seen, "duplicate Lean name")
        seen.add(name)
        text = "{" + ", ".join(map(lean, q["words"])) + "}"
        defs = "def code" + name + " : Finset (Finset (Fin 6)) :=\n  " + text + "\n"
        roles = (
            "have h : Obstruction code"
            + name
            + " "
            + " ".join(map(lean, q["closed_certificate"]))
            + " := by"
        )
        need(
            defs in source and roles in source and "theorem noClosed" + name + " " in source,
            "Lean inputs do not agree",
        )
    need(len(seen) == 6, "incomplete Lean crosscheck")


def ancestor(r, pool, stack):
    if "base" not in r:
        return r
    k = r["case"], r["base"]
    need(k not in stack, "cyclic source")
    p = pool[k]
    need(source_code(p) == source_code(r) and p["problem"] == r["problem"], "changed case")
    if "map" in r:
        check_map(r, p)
    else:

        def normal(v):
            g = math.gcd(*v[:-1])
            return tuple(x // g for x in v[:-1])

        need(r["dimension"] == p["dimension"], "different parent dimension")
        for rows, old in zip(r["regions"], p["regions"], strict=True):
            need(
                set(map(normal, rows)) <= set(map(normal, old)), "unexpected normal direction"
            )
    return ancestor(p, pool, stack | {k})


def display(d):
    return str(d) if d is not None else "infinite"


def report(q):
    return [
        q["case"],
        *[display(q[x]) for x in ("odim", "cdim", "nddim")],
        q["rule"],
        " ".join(q["certificate"]),
        q["closed_rule"],
        " ".join(q["closed_certificate"]),
        q.get("drawing", ""),
        q.get("closed_drawing", ""),
        " ".join(q["words"]),
        "https://lefttosolve.com/neurology/p/" + q["problem"],
        " ".join(q["source_ids"]),
    ]


COLUMNS = [
    "case",
    "open",
    "closed",
    "nondegenerate",
    "open argument",
    "open roles",
    "closed argument",
    "closed roles",
    "open drawing",
    "closed drawing",
    "words",
    "project",
    "archive IDs",
]


def verify():
    bounds = read("bounds.json")
    inputs = read("inputs.json")
    cases = {q["case"]: q for q in bounds}
    need(
        len(cases) == len(bounds) == len(set(q["problem"] for q in bounds)) == 50,
        "each problem should occur exactly once",
    )
    need(
        set(cases)
        == {f"{s} ({n})" for s in ("A.1", "A.2", "A.3", "B.1", "B.2") for n in range(1, 11)},
        "missing appendix number",
    )
    src = table("crosswalk.csv")
    need(len(src) == 63 and {r["appendix"] for r in src} == set(cases), "crosswalk")
    points = audit(inputs, read("exclusions.json"), table("witnesses.csv"))
    memo = {(q["case"], q["identifier"]): q for q in inputs}
    need(len(memo) == len(inputs), "duplicate drawing")
    pool = {(q["case"], q["identifier"]): q for q in read("ancestors.json")}
    for r, current, s in zip(read("starting.json"), inputs, table("sources.csv"), strict=True):
        need(
            all(current[k] == r[k] for k in ("case", "problem", "words", "dimension", "kind")),
            "changed input",
        )
        need(current["identifier"] == s["drawing"], "incorrect drawing ID")
        need(
            all(abs(a) <= 3 for reg in current["regions"] for v in reg for a in v),
            "height exceeded",
        )
        if s["compact method"] == "unchanged":
            need(r["regions"] == current["regions"], "not unchanged")
        if s["compact method"] == "offsets":

            def normals(group):
                return {tuple(i // math.gcd(*v[:-1]) for i in v[:-1]) for v in group}

            for old, new in zip(r["regions"], current["regions"], strict=True):
                need(normals(new) <= normals(old), "different direction")
        if current["kind"] == "closed":
            from check_hulls import check_hulls

            check_hulls(current)

        spec = cases[r["case"]]
        need(
            spec["problem"] == r["problem"] and source_code(spec) == source_code(r),
            "wrong target for drawing",
        )
        a = ancestor(r, pool, set())
        need(
            [
                r["case"],
                r["kind"],
                r["identifier"],
                r.get("base", ""),
                a["source"],
                a["identifier"],
                a.get("file", ""),
                a.get("sha256", ""),
            ]
            == [
                s[k]
                for k in (
                    "case",
                    "mode",
                    "earlier drawing",
                    "parent",
                    "original source",
                    "original id",
                    "original file",
                    "original sha256",
                )
            ],
            "incorrect source",
        )
    tally = Counter()
    used = set()
    for q, record in zip(bounds, table("dimensions.csv"), strict=True):
        case = q["case"]
        ids = [
            r["original_id"]
            for r in src
            if r["appendix"] == case
            and r["lefttosolve"] == q["problem"]
            and r["printed_to_archive"] == "123456"
        ]
        need(ids == q["source_ids"] and ids, "unmatched printed labels")
        check_lower(q)
        check_closed(q)
        o, c, n = q["odim"], q["cdim"], q["nddim"]
        for d, mode, label in ((o, "open", "drawing"), (c, "closed", "closed_drawing")):
            if d is None:
                need(label not in q, "unexpected finite drawing")
                continue
            k = case, q[label]
            r = memo[k]
            need(r["dimension"] == d and r["kind"] in (mode, "both"), "wrong upper bound")
            used.add(k)
        if o is None or c is None:
            need(n is None, "nondegenerate would imply both")
        else:
            r = memo[case, q["drawing"]]
            need(
                r["kind"] == "both" and r["dimension"] == n == max(o, c), "missing joint bound"
            )
        need(record == dict(zip(COLUMNS, report(q), strict=True)), "incorrect CSV")
        tally[(o, c, n)] += 1
    need(set(memo) == used, "unused drawing")
    check_lean(bounds, (ROOT / "ClosedCode.lean").read_text(encoding="utf-8"))
    print("Checked source IDs, all finite hypotheses, exact masks, CSV and Lean inputs.")
    print("Counts in order (open, closed, nondegenerate) using the paper arguments")
    for k, v in tally.items():
        print("(" + ", ".join(map(display, k)) + ")", v)
    return tally, points


if __name__ == "__main__":
    verify()

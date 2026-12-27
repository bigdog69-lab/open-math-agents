"""Find alternative integral offsets after fixing the compact direction templates.

Optional example of the search method. The checker needs only verify_bounds.py
and its local imports. No solver output is trusted without exact enumeration.
"""

from pathlib import Path
import sys
import json
import z3
from search import circuits, assemble, arrangements, bitinds, compute, masks, key
from verify import need


def seek(r, N, G, h, ms=15000):
    # Collect oriented dependencies for each choice of inactive failures.
    req = set(masks(r["words"]))
    cs = circuits(N)
    ar = arrangements(G)
    if any(not ar[m] for m in req):
        return
    support = {}
    for j, (p, n, v) in enumerate(cs):
        support.setdefault(p, []).append((n, j + 1))
        support.setdefault(n, []).append((p, -j - 1))
    # If all sign-sensitive dependencies are positive then a strict atom exists.
    allrules = set()
    dis = []
    for m, branches in enumerate(ar):
        if m in req:
            dis.append([])
        for p, n in branches:
            opts = frozenset(
                j for u, x in support.items() if not u & ~p for v, j in x if not v & ~n
            )
            if m in req:
                dis[-1].append(opts)
            elif not opts:
                return
            else:
                allrules.add(opts)

    # Remove repeated or dominated clauses before constructing the solver.
    def minimal(ss):
        v = []
        for o in sorted(set(ss), key=len):
            if not any(q <= o for q in v):
                v.append(o)
        return v

    needed = sorted([minimal(clauses) for clauses in dis], key=len)
    ex = minimal(allrules)
    # A dependency shared by all ways to realize a word must pass.
    # A single remaining way of excluding a branch must also be enforced.
    fixed = set()
    for u in needed:
        fixed.update(set.intersection(*map(set, u)))
    if any(-j in fixed for j in fixed):
        return
    fixedbad = set()
    while True:
        new = False
        nex = []
        for f in ex:
            q = f - fixed
            if not q:
                return
            if q & fixedbad:
                continue
            if len(q) == 1:
                j = next(iter(q))
                if j not in fixedbad:
                    fixedbad.add(j)
                    new = True
                    if r["kind"] == "both":
                        fixed.add(-j)
            else:
                nex.append(q)
        if fixedbad & fixed:
            return
        ex = nex
        rem = []
        for u in needed:
            w = [o - fixed for o in u if not o & fixedbad]
            if not w:
                return
            if not all(w):
                continue
            extra = set.intersection(*map(set, w))
            if extra:
                fixed.update(extra)
                new = True
            rem.append(w)
        needed = rem
        if not new:
            break
    S = z3.SolverFor("QF_LIA")
    S.set(timeout=ms)
    b = [z3.Int("b%d" % i) for i in range(len(N))]
    for v in b:
        S.add(v <= h, v >= -h)
    from functools import lru_cache

    # A zero right side suffices to contradict a strict inequality.
    # For a joint drawing demand a strict sign in either direction.
    @lru_cache(None)
    def atom(j, want):
        p, n, v = cs[abs(j) - 1]
        x = z3.Sum([a * b[i] for i, a in v])
        if j < 0:
            x = -x
            p, n = n, p
        if r["kind"] == "open":
            if p:
                return x > 0 if want else x <= 0
            else:
                return x >= 0 if want else x < 0
        return x > 0 if want else x < 0

    for j in fixed:
        S.add(atom(j, True))
    for j in fixedbad:
        S.add(atom(j, False))
    for q in minimal(ex):
        S.add(z3.Or(*[atom(j, False) for j in q]))
    for u in needed:
        S.add(z3.Or(*[z3.And(*[atom(j, True) for j in q]) for q in minimal(u)]))
    res = S.check()

    if res != z3.sat:
        return
    model = S.model()
    rows = [[*n, model.eval(v).as_long()] for n, v in zip(N, b)]
    result = [[rows[j] for j in bitinds(g)] for g in G]
    q = {k: r[k] for k in ["case", "problem", "dimension", "words", "kind", "identifier"]}
    q["regions"] = result
    for mode in ["open", "closed", "strict"] if r["kind"] == "both" else [r["kind"]]:
        need(set(compute(q, mode == "closed", mode == "strict")) == req, "wrong code")
    return q


def main(out, which):
    root = Path(__file__).resolve().parent
    out.mkdir(parents=True, exist_ok=True)
    tried = solved = 0
    for r in json.loads((root / "inputs.json").read_text()):
        if r["kind"] == "closed" or which and key(r) not in which:
            continue
        P, G = assemble(r)
        N = [row[:-1] for row in P]
        tried += 1
        q = seek(r, N, G, 3)
        if q is None:
            print(key(r), "no alternate result within the settings", flush=True)
            continue
        with (out / (key(r) + ".json")).open("x", encoding="utf-8") as f:
            json.dump(q, f, ensure_ascii=False, indent=2)
        print(key(r), "checked", flush=True)
        solved += 1
    need(tried > 0 and (not which or tried == len(set(which))), "unknown case")
    print(solved, "solutions validated for", tried, "templates.")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("Usage: python3 compact.py EMPTY_DIRECTORY [A.1-2 ...]")
    main(Path(sys.argv[1]), sys.argv[2:])

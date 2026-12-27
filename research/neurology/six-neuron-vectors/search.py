"""Search for stable drawings by translating supporting hyperplanes.
Find all minimal dependencies between rows of fixed normals. A missing sign
pattern needs a strict infeasibility certificate, while every desired word
has a witness with strict margins. Independently verify using exact arithmetic.
"""

from pathlib import Path
import collections
import itertools
import json
import math
import sys
import z3
from check import compute, masks, point
from verify import need


def key(r):
    return r["case"].replace(" ", "").replace("(", "-").replace(")", "")


def prim(t):
    g = math.gcd(*t)
    need(g > 0, "zero row")
    return tuple(a // g for a in t)


def trim(r):
    reg = []
    for group in r["regions"]:
        old = sorted(set(prim(row) for row in group))
        keep = []
        for j, v in enumerate(old):
            active = [(a[:-1], a[-1], True) for a in old if a != v]
            if (
                point(active + [(tuple(-q for q in v[:-1]), -v[-1], False)], r["dimension"])
                is not None
            ):
                keep.append(list(v))
        need(bool(keep), "unconstrained region")
        reg.append(keep)
    return dict(r, regions=reg)


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    if len(rows) == 2:
        return rows[0][0] * rows[1][1] - rows[0][1] * rows[1][0]
    if len(rows) == 3:
        (a, b, c), (d, e, f), (g, h, i) = rows
        return a * (e * i - f * h) + b * (f * g - d * i) + c * (d * h - e * g)
    return sum(
        (-1) ** j * val * det([r[:j] + r[j + 1 :] for r in rows[1:]])
        for j, val in enumerate(rows[0])
    )


def circuits(N):
    d = len(N[0])
    m = len(N)
    cs = []
    for size in range(2, d + 2):
        for ix in itertools.combinations(range(m), size):
            for cols in itertools.combinations(range(d), size - 1):
                rows = [[N[i][j] for j in cols] for i in ix]
                vec = [(-1) ** k * det(rows[:k] + rows[k + 1 :]) for k in range(size)]
                if not any(vec):
                    continue
                if not all(vec):
                    break
                if not all(sum(N[i][j] * k for i, k in zip(ix, vec)) == 0 for j in range(d)):
                    break
                coef = prim(vec)
                p = sum(1 << i for i, k in zip(ix, coef) if k > 0)
                n = sum(1 << i for i, k in zip(ix, coef) if k < 0)
                cs.append((p, n, tuple(zip(ix, coef))))
                break
    return cs


def bitinds(k):
    while k:
        v = k & -k
        yield v.bit_length() - 1
        k ^= v


def arrangements(groups):
    all_ar = []
    for mask in range(64):
        p = 0
        for i, g in enumerate(groups):
            if mask >> i & 1:
                p |= g
        choices = [0]
        for i, g in sorted(enumerate(groups), key=lambda q: q[1].bit_count()):
            if (mask >> i) & 1:
                continue
            avail = g & ~p
            if not avail:
                choices = []
                break
            opt = {s | (1 << j) for s in choices if not s & avail for j in bitinds(avail)}
            opt.update(s for s in choices if s & avail)
            choices = []
            for s in sorted(opt, key=int.bit_count):
                if all((s & t) != t for t in choices):
                    choices.append(s)
        all_ar.append([(p, n) for n in choices])
    return all_ar


def assemble(r):
    # Coincident oriented rows use one offset variable across regions.
    planes = []
    groups = []
    ass = {}
    for region in r["regions"]:
        mask = 0
        for v in region:
            v = prim(v)
            if v not in ass:
                ass[v] = len(planes)
                planes.append(v)
            mask |= 1 << ass[v]
        groups.append(mask)
    return planes, groups


def symbols(N, groups, req, maxar=8500):
    ar = arrangements(groups)
    if any(not ar[m] for m in req):
        return None, "desired pattern conflicts with shared rows"
    excluded = [s for m in range(64) if m not in req for s in ar[m]]
    if len(excluded) > maxar:
        return None, "too many inactive choices"
    cs = circuits(N)
    pos = collections.defaultdict(list)
    for idx, (p, n, v) in enumerate(cs):
        pos[p].append((n, idx + 1))
        pos[n].append((p, -idx - 1))
    rules = set()
    for p, n in excluded:
        opts = []
        for q, options in pos.items():
            if q & ~p:
                continue
            opts.extend(idx for u, idx in options if not u & ~n)
        if not opts:
            return None, "no matching strict contradiction"
        rules.add(tuple(opts))
    return (cs, rules), None


def solve(r, timeout=60000):
    P, G = assemble(trim(r))
    N = [x[:-1] for x in P]
    d = r["dimension"]
    m = len(P)
    req = masks(r["words"])
    if m > 24 or (d >= 4 and m > 13):
        return "large"
    pair, err = symbols(N, G, req)
    if err:
        return err
    cs, rules = pair
    # Incompatible sign choices for absent words are blocked with explicit margins.
    S = z3.SolverFor("QF_LRA")
    S.set(timeout=timeout)
    B = [z3.Real("b%d" % j) for j in range(m)]
    v = [z3.Sum([a * B[i] for i, a in c[2]]) for c in cs]
    # eliminate redundant clauses
    rules2 = []
    for opts in sorted(rules, key=len):
        fs = frozenset(opts)
        if not any(u <= fs for u in rules2):
            rules2.append(fs)
    for opts in rules2:
        S.add(z3.Or(*[v[j - 1] <= -1 if j > 0 else v[-j - 1] >= 1 for j in opts]))
    for mask in req:
        X = [z3.Real("x%d_%d" % (mask, i)) for i in range(d)]
        Q = [z3.Sum([a * b for a, b in zip(n, X) if a]) - b for b, n in zip(B, N)]
        yes = 0
        for i, g in enumerate(G):
            if mask >> i & 1:
                yes |= g
        for j in bitinds(yes):
            S.add(Q[j] <= -1)
        for i, g in enumerate(G):
            if not mask >> i & 1:
                S.add(z3.Or(*[Q[j] >= 1 for j in bitinds(g & ~yes)]))
    status = S.check()
    if status != z3.sat:
        return str(status)
    model = S.model()
    h = [model.eval(bb, model_completion=True).as_fraction() for bb in B]
    C = [prim([u * t.denominator for u in n] + [t.numerator]) for n, t in zip(N, h)]
    reg = [[list(C[j]) for j in bitinds(g)] for g in G]
    tt = {k: r[k] for k in ("case", "problem", "words", "dimension")}
    tt["regions"] = reg
    for mode in ["open", "closed", "strict"]:
        words = compute(tt, mode == "closed", mode == "strict")
        need(sorted(words) == req, r["case"] + " failed " + mode)
    return tt


def main(out, selected):
    # Names can be passed after the output directory, e.g. A.1-2 A.3-7.
    root = Path(__file__).resolve().parent
    old = json.loads((root / "ancestors.json").read_text())
    pool = {(r["case"], r["identifier"]): r for r in old}
    jobs = json.loads((root / "starting.json").read_text())
    out.mkdir(parents=True, exist_ok=True)
    n = 0
    equal = 0
    for row in jobs:
        if not row["identifier"].startswith("ND-"):
            continue
        k = key(row)
        if selected and k not in selected:
            continue
        got = solve(pool[row["case"], row["base"]])
        if isinstance(got, str):
            raise RuntimeError(k + " " + got)
        n += 1
        equal += int(got["regions"] == row["regions"])
        with (out / (k + ".json")).open("x", encoding="utf-8") as f:
            json.dump(got, f, ensure_ascii=False, indent=2)
        print(k, "validated", flush=True)
    need(n > 0 and (not selected or n == len(set(selected))), "unknown or repeated case")
    print(n, "solutions rechecked in all three modes,", equal, "identical row lists.")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        raise SystemExit("Usage: python3 search.py OUTPUT_DIRECTORY [A.1-2 ...]")
    main(Path(sys.argv[1]), sys.argv[2:])

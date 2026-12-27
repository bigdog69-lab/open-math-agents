"""Try a direct sweep, then look for intermediate planar drawings by switching edges.

The dependency graph is exact for assigning each edge its supplied start or
end placement. A negative result from this route search is inconclusive.
"""
from collections import deque
import argparse
import json
import sys

from find import search
from sweep import dot, endpoints, params, sub, vector, vertices


def requires(v, w):
    """Entry i is the transitive set of edges required to switch with or before i."""
    n = len(v)
    out = [{i} for i in range(n)]
    for i in range(n):
        j = (i + 1) % n
        k = (i + 2) % n
        if v[j] != w[j]:
            out[i].add(j)
            out[j].add(i)
        else:
            a, b = sub(v[i], v[j]), sub(v[k], v[j])
            c, d = sub(w[i], w[j]), sub(w[k], w[j])
            if dot(c, b) != dot(a, b):
                out[i].add(j)
            if dot(a, d) != dot(a, b):
                out[j].add(i)
        for h in range(n):
            if h not in (i, j, (i-1) % n):
                edges = [w[i], w[j], v[h], v[(h+1) % n]]
                if next(vertices(params(edges, 0, 2)), None) is not None:
                    out[i].add(h)
    for k in range(n):
        for row in out:
            if k in row:
                row.update(out[k])
    return out


def components(v, w, out):
    n = len(v)
    seen, groups = set(), []
    for i in range(n):
        if i in seen or (v[i] == w[i] and v[(i+1) % n] == w[(i+1) % n]):
            continue
        g = sorted(j for j in out[i] if i in out[j])
        groups.append(g)
        seen.update(g)
    return sorted(groups, key=lambda g: (len(out[g[0]]), g[0]))


def state(v, w, picked):
    return [y if i in picked else x for i, (x, y) in enumerate(zip(v, w, strict=True))]


def try_two(v, w, out, groups, budget):
    """Test a bounded number of closed subsets as intermediate states."""
    size = len(groups)
    if size < 2 or budget <= 0:
        return None
    movable = set().union(*groups)
    seen = {frozenset()}
    queue = deque([frozenset()])
    checked = 0
    while queue:
        seed = queue.popleft()
        for group in groups:
            picked = seed.union(out[group[0]]) & movable
            if picked in seen or picked == movable:
                continue
            seen.add(picked)
            queue.append(picked)
            mid = state(v, w, picked)
            first = search(dict(start=v, end=mid))
            if first["status"] == "joined":
                last = search(dict(start=mid, end=w))
                if last["status"] == "joined":
                    return [mid], [first, last]
            checked += 1
            if checked >= budget:
                return None
    return None


def solve(data, budget=64):
    v, w = ([vector(x, 2) for x in data[k]] for k in ("start", "end"))
    endpoints(v, w)
    direct = search(dict(start=v, end=w))
    if direct["status"] == "joined":
        return dict(status="joined", via=[], legs=[direct])
    out = requires(v, w)
    groups = components(v, w, out)
    meta = dict(direct=direct["status"], blocks=groups)
    two = try_two(v, w, out, groups, budget)
    if two:
        return dict(status="joined", via=two[0], legs=two[1], **meta)
    # Fallback in dependency order. Each step switches one strongly connected class.
    chain, legs, picked = [v], [], set()
    for group in groups:
        picked.update(out[group[0]])
        mid = state(v, w, picked)
        step = search(dict(start=chain[-1], end=mid))
        if step["status"] != "joined":
            return dict(status="unresolved", blocked_step=group, **meta)
        chain.append(mid)
        legs.append(step)
    if chain[-1] != w:
        raise ArithmeticError("incomplete switching sequence")
    return dict(status="joined", via=chain[1:-1], legs=legs, **meta)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("path", help="file containing start and end drawings")
    ap.add_argument("--full", action="store_true", help="include all the sweep parameters")
    ap.add_argument("--budget", type=int, default=64, help="max trials of a single intermediate")
    args = ap.parse_args()
    try:
        with open(args.path, encoding="utf-8") as f:
            data = json.load(f)
        result = solve(data, args.budget)
    except (ValueError, OSError, TypeError, KeyError, ZeroDivisionError) as exc:
        print(json.dumps(dict(status="invalid", reason=str(exc))))
        return 2
    if result["status"] == "joined" and not args.full:
        legs = result.pop("legs")
        result["sweeps"] = len(legs)
    print(json.dumps(result, default=str))
    return 0 if result["status"] == "joined" else 1


if __name__ == "__main__":
    sys.exit(main())

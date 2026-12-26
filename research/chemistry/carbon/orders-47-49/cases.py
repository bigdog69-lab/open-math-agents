"""Generate the possible inner graphs around an edge of two degree-three vertices."""
from functools import lru_cache
from itertools import combinations, permutations, product
import pynauty

# The central pair is 0,1. The four stems are 2..5. Leaf k (0..11)
# has vertex number 6+k, belongs to stem 2+k//3, and to side k//6.
# Vertices 18..n-1 lie outside this tree. A block lists their leaf neighbours.
GROUPS = range(4)
LEAVES = [range(3*i,3*i+3) for i in GROUPS]
CROSS = list(product((0,1),(2,3)))
LOCAL = [a+b+c+d for a,b,c,d in product(*(permutations(s) for s in LEAVES))]
AUT = [tuple(3*g[t//3]+p[t]%3 for t in range(12))
       for g in permutations(GROUPS) if g[0]//2==g[1]//2 for p in LOCAL]


def relabel(p, blocks):
    return tuple(sorted(tuple(sorted(p[x] for x in b)) for b in blocks))


def exceptions(n):
    # Three parameters: exceptional blocks, optional cross edge between leaves
    # 0 and 6, and units of slack spent in the two central balls.
    yield (), False, 0
    if n==49:
        return
    yield (), True, 2
    yield ((0,3,6,9),), False, 2
    yield ((0,3),), False, 1
    yield ((0,3,6),), False, 1
    # Two blocks costing one each. A repeated pair of leaves costs two
    # more through a square and is therefore impossible here.
    single = []
    for v in product(*[[None,*s] for s in LEAVES]):
        if (None not in v[:2]) + (None not in v[2:]) == 1:
            single.append(tuple(x for x in v if x is not None))
    pool = {tuple(sorted((a,b))) for a,b in combinations(single,2)
            if len(set(a)&set(b)) < 2}
    while pool:
        pair = min(pool)
        yield pair, False, 2
        pool.difference_update(relabel(p,pair) for p in AUT)


def degrees(blocks):
    return tuple(sum(s in b for b in blocks) for s in range(12))


@lru_cache(None)
def matrices(n, i, j, fixed):
    # Each set of ordinary blocks between stems i,j is a 3-by-3 binary
    # matrix, except that at most one entry in the whole graph can be two.
    base = tuple((a,b) for row in fixed for a in row for b in row
                 if a//3==i and b//3==j)
    pairs = list(product(LEAVES[i],LEAVES[j]))
    ans = []
    for mask in range(512):
        selected = tuple(v for k,v in enumerate(pairs) if (mask>>k)&1)
        entries = selected + base
        misses = sum(not any(s in v for v in entries) for s in (*LEAVES[i],*LEAVES[j]))
        copies = len(entries)-len(set(entries))
        cost = misses+2*copies
        # At 49 each repeated incidence of an opposite leaf beyond the
        # first eats one unit of the global two-unit excess. A doubled pair
        # consumes two repeats as well as a square, so only binary blocks remain.
        if n==49 and 2*len(entries)+misses-6>2:
            continue
        if cost > (2 if n==47 else 6):
            continue
        ans.append((selected,degrees(selected),cost))
        if cost==0 and n==47:
            for pair in selected:
                more = tuple(sorted(selected+(pair,)))
                ans.append((more,degrees(more),2))
    return ans


def expand(n, exc, edge, spent):
    allowance = 2 if n==47 else 6
    fixed = exc + (((0,6),) if edge else ())
    subgroup = tuple(p for p in LOCAL if relabel(p,fixed)==fixed)
    # For stem i count other leaf incidences at its outer neighbours.
    consumption = tuple(sum(len(b)-1 for b in exc if any(x//3==i for x in b))
                        for i in GROUPS)
    limit = tuple(54-n-2*int(edge and i in (0,2)) for i in GROUPS)

    @lru_cache(None)
    def options(i,j,group):
        # Keep a lexicographically least representative, then only permutations
        # stabilizing all choices so far. A missed symmetry only adds work.
        result = []
        projections = {tuple(p[x] if x//3 in (i,j) else x for x in range(12))
                       for p in group}
        for pairs,use,cost in matrices(n,i,j,fixed):
            if cost>allowance-spent or any(relabel(p,pairs)<pairs for p in projections):
                continue
            sub = tuple(p for p in group if relabel(p,pairs)==pairs)
            result.append((pairs,use,cost,sub))
        return result

    def extend(level, group, ls, degree, count, budget):
        over = sum(max(0,count[i]-limit[i]) for i in GROUPS)
        if over>budget:
            return
        # A remaining block with k entries can hit at most k of three
        # opposing leaves. Even in the best case it contributes three to
        # (incidence count + misses) for each of its two stems.
        if n==49:
            left = [sum(i in p for p in CROSS[level:]) for i in GROUPS]
            if sum(max(0,count[i]+3*left[i]-limit[i]) for i in GROUPS)>budget:
                return
        if level==4:
            blocks = list(exc+ls)
            for s in range(12):
                blocks.extend([(s,)]*(3-degree[s]))
            if len(blocks)<=n-18:
                blocks.extend([()]*(n-18-len(blocks)))
                yield tuple(sorted(blocks, key=lambda b:(not b,b))),edge
            return
        i,j = CROSS[level]
        for pairs,use,cost,sub in options(i,j,group):
            if cost+over>budget:
                continue
            m = list(count)
            m[i] += len(pairs)
            m[j] += len(pairs)
            if m[i]>limit[i]+budget-cost or m[j]>limit[j]+budget-cost:
                continue
            d = tuple(a+b for a,b in zip(degree,use))
            if max(d)<=3:
                yield from extend(level+1,sub,ls+pairs,d,tuple(m),budget-cost)
    yield from extend(0,subgroup,(),degrees(fixed),consumption,allowance-spent)
    options.cache_clear()


def edges(core):
    blocks,extra = core
    return ([(0,1)] + [(2+i,i//2) for i in GROUPS] +
            [(6+i,2+i//3) for i in range(12)] + ([(6,12)] if extra else []) +
            [(6+s,18+i) for i,b in enumerate(blocks) for s in b])


def adjacency(core):
    n = 18+len(core[0])
    ad = [set() for _ in range(n)]
    for i,j in edges(core):
        ad[i].add(j)
        ad[j].add(i)
    if not (list(map(len,ad[:18]))==[3]*2+[4]*16 and max(map(len,ad))<=4):
        raise ArithmeticError("wrong degree")
    return ad


def key(core):
    n = 18+len(core[0])
    # Only merge graphs after explicitly relabelling their edge lists.
    # We need a permutation preserving each layer, not a trusted isomorphism test.
    colors = [set(range(2)),set(range(2,6)),set(range(6,18)),set(range(18,n))]
    graph = pynauty.Graph(n, directed=False, vertex_coloring=colors,
                         adjacency_dict={i:sorted(t) for i,t in enumerate(adjacency(core))})
    order = pynauty.canon_label(graph)
    if sorted(order)!=list(range(n)):
        raise ArithmeticError("invalid permutation")
    p = [0]*n
    for i,j in enumerate(order):
        p[j] = i
    return tuple(tuple(sorted(p[i] for i in c)) for c in colors), relabel(p,edges(core))


def generate(n):
    seen = set()
    total = 0
    for case in exceptions(n):
        for core in expand(n,*case):
            total += 1
            code = key(core)
            if code not in seen:
                seen.add(code)
                yield core
    if (total,len(seen))!={47:(14740,2166),49:(5375,761)}[n]:
        raise ArithmeticError(("unexpected count",total,len(seen)))


if __name__=="__main__":
    for n in [47,49]:
        print(n, "distinct inner graphs", len(list(generate(n))))

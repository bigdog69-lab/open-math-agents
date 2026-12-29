"""Finite lemma for a pair of triples through one vertex.

Run with Python 3.10+ and assertions enabled. Only the standard library
is needed. Every pruning decision uses exact integer arithmetic.
"""
from itertools import combinations, permutations, product
from math import gcd
from collections import Counter

counts = Counter()


def augment(a, b):
    assert len(a) == len(b)
    return [row + [x] for row, x in zip(a, b)] + [b + [2]]


def shifted_positive(a):
    """Sylvester's criterion for I + 18 A by fraction-free elimination."""
    n = len(a)
    h = [[18*x + int(i == j) for j,x in enumerate(r)] for i,r in enumerate(a)]
    prev = 1
    for i in range(n):
        pivot = h[i][i]
        if pivot <= 0:
            return False
        for j in range(i+1,n):
            for k in range(j,n):
                z = h[j][k]*pivot - h[i][k]*h[i][j]
                assert z % prev == 0
                h[j][k] = z // prev
        prev = pivot
    return True


def short_null(a):
    """Try short combinations of a nullspace basis. Only successes prune."""
    n = len(a)
    h = [r.copy() for r in a]
    cols = []
    for j in range(n):
        p = len(cols)
        i = next((r for r in range(p,n) if h[r][j]),None)
        if i is None:
            continue
        h[p], h[i] = h[i], h[p]
        for r in range(n):
            if r != p and h[r][j]:
                t = [u*h[p][j] - v*h[r][j] for u,v in zip(h[r],h[p])]
                g = gcd(*t) or 1
                h[r] = [v//g for v in t]
        cols.append(j)
    free = [j for j in range(n) if j not in cols]
    for y in product((-1,0,1),repeat=len(free)):
        if not any(y):
            continue
        w = [0]*n
        for j,z in zip(free,y):
            w[j] = z
        for r,j in enumerate(cols):
            z = -sum(h[r][k]*w[k] for k in free)
            w = [h[r][j]*u for u in w]
            w[j] = z
        g = gcd(*w)
        w = [z//g for z in w]
        if 0 < sum(z*z for z in w) <= 8:
            assert all(sum(x*z for x,z in zip(row,w)) == 0 for row in a)
            return True
    return False


def keep(a):
    if not shifted_positive(a):
        counts['eigenvalue'] += 1
        return False
    if short_null(a):
        counts['short null vector'] += 1
        return False
    return True


def canonical(g):
    orders = list(permutations(range(3)))
    return min(tuple(g[3*i+j if not s else 3*j+i] for i in p for j in q)
               for p,q,s in product(orders,orders,(0,1)))


def examine(g):
    # Root 0. The two labeled triples 1..3 and 4..6 form cliques.
    a = [[1+int(i==j) for i in range(7)] for j in range(7)]
    for i,j in product(range(3),repeat=2):
        a[1+i][4+j] = a[4+j][1+i] = g[3*i+j]
    if not keep(a):
        return
    # Filter each possible column and every pair of possible columns on
    # these seven vertices. Repeated columns are allowed.
    profiles = [[1,*p] for p in product(range(2),repeat=6)
                if keep(augment(a,[1,*p]))]
    allowed = {}
    for i,u in enumerate(profiles):
        a1 = augment(a,u)
        for j,v in enumerate(profiles[:i+1]):
            allowed[i,j] = allowed[j,i] = [e for e in (0,1)
                if keep(augment(a1,v+[e]))]

    def extend(b,chosen):
        t = len(chosen)
        counts[t] += 1
        assert t < 5, ('survivor',b)
        # Add a further clique of three, then a clique of two, all
        # adjacent to 0. Sort profiles within each new clique separately.
        start = 0 if t in (0,3) else chosen[-1]
        for j in range(start,len(profiles)):
            choices = []
            for h,i in enumerate(chosen):
                possible = allowed[i,j]
                if h < 3 <= t:
                    choices.append(possible)
                else:
                    choices.append([1] if 1 in possible else [])
            for edges in product(*choices):
                c = augment(b,profiles[j]+list(edges))
                if keep(c):
                    extend(c,chosen+[j])
    extend(a,[])


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    raw = [g for g in product(range(2),repeat=9) if 2 <= sum(g) <= 7]
    classes = sorted({canonical(g) for g in raw})
    for g in classes:
        examine(g)
    print(len(raw),"binary arrays in",len(classes),"symmetry classes")
    print("Survivors after 0 through 5 extensions", [counts[i] for i in range(6)])
    print("Pruning tests",counts['eigenvalue'],"by shift and",
          counts['short null vector'],"by short null vector")
    print("OK. No twelve-vertex matrix survives.")


if __name__ == "__main__":
    main()

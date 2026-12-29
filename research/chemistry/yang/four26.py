"""Exact check of the 5 + 15 cut in 26 orbitals. Run with assertions enabled.
Uses verify.py for the three-slot Fischer kernels and the Gram sign checks.
All four-slot operations here use the full sixteen-variable polynomial.
"""
from collections import defaultdict
from itertools import permutations, product
from functools import cache
from math import factorial, comb, lcm, prod
from pathlib import Path
import sys
import gzip
import json
from flint import fmpz_mpoly_ctx, fmpz_mat
import verify

ctx = fmpz_mpoly_ctx.get(tuple(f"x{i}{j}" for i in range(4) for j in range(4)))
X = ctx.gens()
one = ctx.constant(1)
zero = ctx.constant(0)

def sign(perm):
    return (-1)**sum(x > y for j,y in enumerate(perm) for x in perm[:j])

def minor(n):
    return sum(sign(p)*prod(X[4*i+j] for i,j in enumerate(p))
               for p in permutations(range(n)))

minors = [minor(n) for n in range(1,5)]

def lower(poly, word, side):
    """Replace one occurrence at a time on one of the two tensor factors."""
    for i,j in word:
        if side == "row":
            poly = sum(X[4*j+r]*poly.derivative(4*i+r) for r in range(4))
        else:
            poly = sum(X[4*r+j]*poly.derivative(4*r+i) for r in range(4))
    return poly

def poly4(row, mu):
    lam,words,num,den,v,values = row
    assert len(lam) == 4 and all(type(n) is int and n >= 0 for n in lam)
    assert sorted(lam,reverse=True) == lam and sum(lam) == sum(mu)
    for word in words:
        counts = lam.copy()
        for i,j in word:
            assert type(i) is type(j) is int and 0 <= i < j < 4 and counts[i] > 0
            counts[i] -= 1
            counts[j] += 1
        assert tuple(counts) == mu
    coeff = verify.gram(v,values,len(words))
    seed = prod(M**(a-b) for M,a,b in zip(minors,lam,lam[1:]+[0]))
    pol = zero
    for i,w in enumerate(words):
        left = lower(seed,w,"row")
        for j,u in enumerate(words):
            if coeff[i,j]:
                pol += int(coeff[i,j])*lower(left,u,"column")
    return pol

def read4(rows,mu,total):
    P = zero
    for k,row in enumerate(rows):
        n,d = row[2:4]
        assert type(n) is type(d) is int and min(n,d)>0 and total%d == 0
        P += (n*(total//d))*poly4(row,mu)
        if (k+1)%20 == 0:
            print(f"  {k+1} of {len(rows)} blocks rebuilt.",flush=True)
    weights = {}
    for t,z in P.to_dict().items():
        t = tuple(map(int,t))
        assert all(sum(t[4*i:4*i+4]) == sum(t[i::4]) == mu[i] for i in range(4))
        u = range(3) if mu[0]==5 else range(1,4)
        key = tuple(t[4*i+j] for i in u for j in u)
        assert key not in weights
        weights[key] = int(z)*prod(map(factorial,t))
    return weights

def crossed(weights, margins):
    """Adjoint of P(Z) -> P(Z - 1) with the off-diagonal sign.
    Retain the subtable avoiding the complemented slot. The omitted row
    and column are fixed by the margins.
    """
    w = {k:(-1)**(sum(margins)-sum(k))*v for k,v in weights.items()}
    for index in range(9):
        i,j = divmod(index,3)
        out = defaultdict(int)
        for k,v in w.items():
            if not v:
                continue
            room = min(margins[i]-sum(k[3*i:3*i+3]),margins[j]-sum(k[j::3]))
            for r in range(room+1):
                u = k[:index]+(k[index]+r,)+k[index+1:]
                out[u] += comb(u[index],k[index])*v
        w = out
    return w

def plain_tables():
    """All exponent tables with row and column margins (5,5,5,6)."""
    def rec(n,cap):
        if len(cap)==1:
            if n<=cap[0]:
                yield (n,)
            return
        for i in range(min(n,cap[0])+1):
            for suffix in rec(n-i,cap[1:]):
                yield (i,)+suffix
    def fill(m,cap):
        if len(m)==1:
            yield (cap,)
            return
        for row in rec(m[0],cap):
            for rest in fill(m[1:],tuple(x-y for x,y in zip(cap,row))):
                yield (row,)+rest
    yield from fill((5,5,5,6),(5,5,5,6))

def relabel(t,r,c):
    return tuple(tuple(t[i][j] for j in c) for i in r)

def orbits():
    done = set()
    orders = [(p+(3,),sign(p)) for p in permutations(range(3))]
    for t in plain_tables():
        if t in done:
            continue
        group = set()
        for (r,a),(c,b) in product(orders,repeat=2):
            u = relabel(t,r,c)
            group.add((u,a*b))
            group.add((tuple(zip(*u)),a*b))
        done.update(u for u,_ in group)
        if (t,-1) not in group:
            yield group

def truncate(t):
    return tuple(row[:3] for row in t[:3])

def merge(t):
    """Merge the last two columns. Require the fourth row to use only those."""
    if t[3][0] or t[3][1]:
        return None
    return tuple((a,b,c+d) for a,b,c,d in t[:3])

def both(t):
    return ( (t[0][0], t[0][1], sum(t[0][2:])),
             (t[1][0], t[1][1], sum(t[1][2:])),
             (t[2][0]+t[3][0], t[2][1]+t[3][1], sum(t[2][2:])+sum(t[3][2:])) )

def swap(t):
    return relabel(t,(0,1,3,2),(0,1,3,2))

def check(path):
    data = json.loads(gzip.decompress(path.read_bytes()))
    assert set(data) <= {"plain","dual","first","liftpair","lowerpair","liftsame","lowersame","w","scalars"}
    scalars = {}
    for key,a,b in data.pop("scalars"):
        assert type(a) is type(b) is int and min(a,b)>0 and key not in scalars
        scalars[key] = (a,b)
    assert set(scalars) == {"strict","self"}
    total = 11*lcm(*(row[3] for rows in data.values() for row in rows),
                   *(b for a,b in scalars.values()))
    def weight(key):
        a,b = scalars[key]
        return (total//b)*a
    gap = weight("strict")//11
    transfer = weight("self")//11
    print("Rebuilding four-slot Fischer tests on (5,5,5,6).",flush=True)
    direct = read4(data["plain"],(5,5,5,6),total)
    print("Rebuilding four-slot Fischer tests on (20,5,5,5).",flush=True)
    dual = crossed(read4(data["dual"],(20,5,5,5),total),(5,5,5))
    print("Rebuilding four-slot Fischer tests on (21,5,5,6).",flush=True)
    first = crossed(read4(data["first"],(21,5,5,6),total),(5,5,6))
    print("Rebuilding the three-slot tests.",flush=True)
    def test(label,q):
        if label not in data:
            return defaultdict(int)
        z,scale = verify.rhs(5,q,26,data[label])
        assert total % scale == 0
        return {t:(total//scale)*v for t,v in z.items()}
    U,V = test("lowerpair",6),test("liftpair",6)
    C,D = test("lowersame",5),test("liftsame",5)
    W = test("w",15)
    @cache
    def mergeweight(t):
        return verify.transpose_cross(t,2,26,(5,5,11),W)

    def coeff(t):
        key = tuple(x for r in t[:3] for x in r[:3])
        z = direct.get(key,0)+dual.get(key,0)+mergeweight(both(t))
        z += first.get(tuple(x for r in t[1:] for x in r[1:]),0)
        for m,L,K in ((t,C,D),(swap(t),U,V)):
            if m[3][3] == sum(m[3]):
                a = truncate(m)
                z += L[a]-60*K[a]
            b = merge(m)
            if b is not None:
                z += 11*K[b]
        # Unchanged third y. The F functional merges the other two slots.
        if t[2][2] == 5:
            z += gap*(11*int(t[0][0]==5)-60*int(t[0][0]==t[1][1]==5))
            z += transfer*(98*t[0][0]*int(t[3][3]==6)-11*t[0][0])
        return z

    # Relations from the signed exchange and transpose symmetries after
    # a one-sided merge. Use just a generating set of the exchanges.
    groups = list(orbits())
    n = len(groups)
    assert n == 877
    residual = [sum(s*coeff(t) for t,s in g) for g in groups]
    equations = []
    for which in ("pair","same"):
        row = defaultdict(lambda:[0]*n)
        for j,g in enumerate(groups):
            for t,s in g:
                v = merge(t if which=="same" else swap(t))
                if v is not None:
                    row[v][j] += s
        for v,a in list(row.items()):
            h = row[tuple(zip(*v))]
            equations.append([u-w for u,w in zip(a,h)])
            if which=="same":
                h = row[(v[0],v[2],v[1])]
                equations.append([u+w for u,w in zip(a,h)])
    rank = fmpz_mat(equations).rank()
    print('Rank of the merge relations',rank,flush=True)
    assert fmpz_mat(equations+[residual]).rank() == rank
    blocks = sum(map(len,data.values()))
    print(f"OK {path.name}, degrees 5 and 15, 26 orbitals, bound 60/11. "
          f"{blocks} positive tests and two positive scalar weights. "
          f"{n} independent table variables before {rank} merge equations.",flush=True)

if __name__ == "__main__":
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit("Enable assertions and pass the compressed certificate path.")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(30000)
    check(Path(sys.argv[1]))

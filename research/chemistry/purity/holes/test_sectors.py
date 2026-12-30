"""Exact checks of the two-colour transfer identity in the proof.

Only Python 3.10+ is needed. The terms use real, integer determinant amplitudes
and no normalizations. The proof allows arbitrary complex amplitudes.
"""
from collections import defaultdict
from itertools import combinations
from math import comb
from random import Random


def sign(I, J):
    return (-1)**sum(i > j for i in I for j in J)


def minor(I, J):
    return tuple(i for i in I if i not in J)


def split(I, b):
    return [tuple(c) for c in combinations(I, b)]


def mixed_gram(x, color, j, ell):
    by_rest = defaultdict(dict)
    for I, z in x.items():
        X = tuple(i for i in I if i < color)
        Y = tuple(i for i in I if i >= color)
        for A in split(X, j):
            for B in split(Y, ell):
                part = A+B
                tail = minor(I, part)
                by_rest[tail][part] = sign(part, tail)*z
    gram = defaultdict(int)
    for column in by_rest.values():
        for A, z in column.items():
            for B, w in column.items():
                gram[A, B] += z*w
    return gram


def direct(x, y, c, a, b):
    out = defaultdict(int)
    for I, u in x.items():
        for J, v in y.items():
            # Move a ordinary particles from the second copy to the first,
            # and b holes in reverse. Product of operators in fixed order.
            for A in split(tuple(i for i in J if i<c and i not in I), a):
                for B in split(tuple(i for i in I if i>=c and i not in J), b):
                    II, JJ = set(I), set(J)
                    z = u*v
                    for i in A+B:
                        z *= (-1)**(sum(t<i for t in II)+sum(t<i for t in JJ))
                        II.symmetric_difference_update({i})
                        JJ.symmetric_difference_update({i})
                    out[tuple(sorted(II)), tuple(sorted(JJ))] += z
    return sum(z*z for z in out.values())


def gen(rng, c, m, left, right):
    L = [A+B for A in split(range(c), left)
         for B in split(range(c, c+m), right)]
    return {I: rng.choice([-3,-2,-1,1,2,3]) for I in rng.sample(L, min(len(L),9))}


def choose(n, k):
    return comb(n,k) if 0 <= k <= n else 0


def check(rng, n, d, m, u, v):
    # c external orbitals, m reference orbitals.
    c = d-m
    h = m-n
    x, y = gen(rng, c, m, u, u+h), gen(rng, c, m, v, v+h)
    w = u+v+h
    assert x and y and w >= 0
    T = {}
    for j in range(min(u,v)+1):
        for ell in range(min(u+h,v+h)+1):
            R = mixed_gram(x, c, j, ell)
            S = mixed_gram(y, c, j, ell)
            T[j,ell] = sum(t*S[B,A] for (A,B),t in R.items())
            assert T[j,ell] >= 0
    count = 0
    for r in range(w+1):
        total = 0
        for a in range(max(0,r-u-h), min(r,v)+1):
            b = r-a
            now = direct(x,y,c,a,b)
            rhs = sum((-1)**(j+ell)*choose(v-j,a-j)*choose(u+h-ell,b-ell)*t
                      for (j,ell),t in T.items())
            assert now == rhs, (n,d,m,u,v,a,b,now,rhs)
            total += now
            count += 1
        grouped = sum((-1)**(j+ell)*choose(w-j-ell, r-j-ell)*t
                      for (j,ell),t in T.items())
        assert total == grouped
    return count, w+1


def main():
    rng=Random(543853)
    ns = pairs = sums = 0
    for n in range(1,7):
        for d in range(n, min(n+4,9)+1):
            for m in range(1,d+1):
                R=range(max(0,n-m), min(n,d-m)+1)
                for u in R:
                    for v in R:
                        a,b=check(rng,n,d,m,u,v)
                        pairs+=a
                        sums+=b
                        ns+=1
    print(f"PASS. {ns} sector pairs, {pairs} transfer norms, {sums} grouped identities.")


if __name__ == "__main__":
    main()

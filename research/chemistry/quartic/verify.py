"""Sign certificates for the three matrices in 'No buffered quartic has four positive ovals'.
Run with Python >= 3.9. Uses only the standard library. All arithmetic is in Z.
"""
from functools import cache
from itertools import combinations_with_replacement
from operator import add

if not __debug__:
    raise RuntimeError("Run without -O so all checks execute.")


# A polynomial is a dictionary mapping exponent vectors to nonzero integers.
class Poly(dict):
    def __add__(self, other):
        other = poly(other)
        out = Poly(self)
        for m, c in other.items():
            out[m] = out.get(m, 0) + c
            if not out[m]:
                del out[m]
        return out

    def __neg__(self):
        return Poly((m, -c) for m, c in self.items())

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        out = Poly()
        other = poly(other)
        for i, c in self.items():
            for j, d in other.items():
                m = tuple(map(add, i, j))
                out[m] = out.get(m, 0) + c*d
        return Poly((m, c) for m, c in out.items() if c)

    __radd__ = __add__
    __rmul__ = __mul__


def poly(n):
    if isinstance(n, Poly):
        return n
    assert type(n) is int
    return Poly({(0,)*8: n}) if n else Poly()


def var(i):
    return Poly({tuple(int(j == i) for j in range(8)): 1})


a, b, c, u, v, x, y, z = map(var, range(8))
S, T, K = a+b+c, a*b+b*c+c*a, a*b*c
s, r = y-u*x, z-v*x

# Each word spells one boundary monomial, in the row order of the paper.
rows = {
    "A": "xxxx yyyy xxxy xxxz yyyz zzzy yyzz",
    "B": "xxxx yyyy xxxy yyyx zzzx zzzy xxyy",
    "C": "zzzz xxxz yyyx yyyz zzzx zzzy xxzz",
}


def coefficient(f, word):
    exps = tuple(word.count(j) for j in "xyz")
    assert sum(exps) == 4 and min(exps) == 0
    return Poly((m[:5]+(0,)*3, n) for m, n in f.items() if m[5:] == exps)


def cofactors(case):
    e = -1 if case == "B" else 1
    conics = (s*s-e*S*s*x+T*x*x-e*K*r*x,
              K*r*r-e*T*r*x+S*x*x-e*s*x, s*r-x*x)
    products = [f*g for f, g in combinations_with_replacement(conics, 2)]
    M = [[coefficient(f, word) for f in products] for word in rows[case].split()]
    assert len(M) == 7 and len(products) == 6

    @cache
    def det(I):
        # Rows I, last len(I) columns. Expand along the first of those columns.
        if not I:
            return poly(1)
        return sum((-1)**j * M[i][6-len(I)] * det(I[:j]+I[j+1:])
                   for j, i in enumerate(I))

    W = [(-1)**(i+1)*det(tuple(j for j in range(7) if j != i)) for i in range(7)]
    for col in zip(*M):
        assert not sum(q*f for q, f in zip(W, col))
    return W


def specialize(case, f):
    # Reuse four exponent slots for the new indeterminates p, q, t, h.
    p, q, t, h = map(var, range(4))
    if case == "A":
        base = (p, q, t, poly(1), 1+h)
    if case == "B":
        base = (poly(1), 1+p, 1+p+q, 1+p+q+t, 1+h)
    if case == "C":
        base = (1+p, 1+q, 1+t, poly(-1), h-1)

    @cache
    def power(i, n):
        return poly(1) if n == 0 else base[i] * power(i, n-1)

    D = max(m[4] for m in f)
    total = poly(0)
    for (i, j, k, l, m, *rest), n in f.items():
        assert not any(rest)
        # In C, v = (h-1)/(ab). Multiply the cofactor by (ab)^D.
        shift = D-m if case == "C" else 0
        total += n * power(0, i+shift) * power(1, j+shift) * power(2, k) \
                   * power(3, l) * power(4, m)
    return total


if __name__ == "__main__":
    for case in "ABC":
        target = -1 if case == "B" else 1
        sizes = []
        for cofactor in cofactors(case):
            f = specialize(case, cofactor)
            assert f and all(target*n > 0 for n in f.values())
            if case == "C":
                assert any(m[3] == 0 for m in f)  # Even at h = 0.
            sizes.append(len(f))
        print(case, "positive" if target == 1 else "negative", *sizes, flush=True)
    print("Verified all 21 signs and all 18 entries of the three row relations.")

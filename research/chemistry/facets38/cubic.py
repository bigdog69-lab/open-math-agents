"""A certificate for simultaneous neighbours in the cubic computation.
All coordinates are those of the supplied cell. The algebraic relations
and factorizations are checked by exact polynomial multiplication each time.
"""

from itertools import combinations_with_replacement as monomials, product
from collections import defaultdict
from functools import lru_cache


class Poly(dict):
    # A monomial is the sorted list of its factors, with multiplicities.
    def __neg__(self):
        return Poly((i, -a) for i, a in self.items())

    def __add__(self, z):
        if type(z) is int:
            if z == 0:
                return self
            z = {(): z}
        v = Poly(self)
        for k, u in z.items():
            v[k] = v.get(k, 0) + u
            if not v[k]:
                del v[k]
        return v

    __radd__ = __add__

    def __sub__(self, q):
        return self + (-q)

    def __mul__(self, q):
        if type(q) is int:
            return Poly((k, b * q) for k, b in self.items() if b * q)
        v = defaultdict(int)
        for k, b in self.items():
            for s, t in q.items():
                v[tuple(sorted(k + s))] += b * t
        return Poly((k, b) for k, b in v.items() if b)

    __rmul__ = __mul__

    def positive(self):
        return bool(self) and all(x > 0 for x in self.values())

    def coeff(self, n):
        assert all(len(k) == n for k in self)
        return [self.get(k, 0) for k in monomials(range(4), n)]


def linear(seq):
    return Poly(((i,), x) for i, x in enumerate(seq) if x)


def det(a, b, c):
    return sum(a[i] * (b[j] * c[k] - b[k] * c[j]) for i, j, k in [(0, 1, 2), (1, 2, 0), (2, 0, 1)])


# A proof supplies three quadruples (candidate, other sites)
# and the sign chosen for each determinant, then any supporting inequalities.
# The three factorizations are verified here, including their signs.
def system(A, V, S, H, mode=0):
    assert S % 4 == 0 and H == [[1, 0, 0, 0, 1, 0, 0, 0, 1]]
    a = S // 4
    x, y, z = map(linear, zip(*V))
    u = linear([a] * 4)
    J = 4 * x * y - 4 * x * z + 6 * x * u + 2 * y * y - 2 * y * z + y * u + z * u - 2 * u * u
    K = 4 * x * y + 2 * y * y - y * u + 2 * z * u - 2 * u * u
    L = 4 * x * z - 6 * x * u - 2 * y * y - 2 * y * z + y * u + 4 * z * z - 9 * z * u + 6 * u * u
    assert not ((u - 2 * y) * J + 2 * (u + y - z) * K + u * L)
    factors = (
        x * y + x * z - 3 * x * u - y * u + u * u,
        -x * x - x * u + y * z - 2 * y * u - z * u + 2 * u * u,
        x * x + z * z - 4 * z * u + 3 * u * u,
        (x - z + u) * (x + z - u),
        -x * x - x * u - y * z + z * u,
    )
    scale = (4, 4, 8, 8, 4, 4)
    alt = []
    if mode:
        from relations import relations

        def expand(terms, degree):
            ans = Poly()
            for exponents, value in terms.items():
                assert 0 <= sum(exponents) <= degree
                p = Poly({(): value})
                for basis, n in zip((x, y, z, u), (*exponents, degree - sum(exponents))):
                    for _ in range(n):
                        p = p * basis
                ans = ans + p
            return ans

        for spec, items in relations.items():
            for t in items:
                alt.append((spec, expand(t[0], 1), expand(t[1], 3), expand(t[2], 3)))
        spec, w, uu, vv = alt[mode - 1]

    def line(q):
        h, d, e, r, s, f = q
        assert r in (-1, 1) and f in range(6 + len(alt)) and len({h, d, e, s}) == 4
        j, k, l, m = [tuple(map(linear, zip(*A[i]))) for i in (h, d, e, s)]
        # In a cubic problem the last coordinate gives the affine
        # squared-norm difference. The others give the displacement.
        D, E, F, G = [r * det(*t) for t in [(k, l, m), (j, l, m), (k, j, m), (k, l, j)]]
        gap = D * j[3] - E * k[3] - F * l[3] - G * m[3]
        if f >= 6:
            assert mode == f - 5 and (h, d, e, r, s) == spec
            assert not (w * gap + a * (uu * K + vv * L))
            return D, E, F, G, w * u
        factor = factors[(0, 1, 2, 3, 3, 4)[f]]
        desired = a * scale[f] * factor * (J, K, L)[f // 2]
        assert gap == desired, (q, gap, desired)
        return D, E, F, G, factor

    return ((uu, vv) if mode else (u - 2 * y, u + y - z)), line


def certify(A, V, S, H, doc, identity):
    rows = doc["rows"]
    f = rows[0][-1]
    mode = f - 5 if f >= 6 else 0
    (l1, l2), line = system(A, V, S, H, mode)
    assert len(rows) == 3 and [r[-1] // 2 for r in rows[1:]] == [1, 2]
    assert mode or f in (0, 1)
    use = set()
    tests = {k: (mu, terms) for k, mu, terms in doc["support"]}

    def check(i, f, n):
        if f.positive():
            return
        scale, terms = tests.pop(i)
        assert type(scale) is int and scale > 0 and f
        use.update(identity(A, n - 1, terms, [scale * t for t in f.coeff(n)]))

    check(0, l1, 3 if mode else 1)
    check(1, l2, 3 if mode else 1)
    for j, row in enumerate(rows):
        h, d, e, r, s, f = row
        use.add(h)
        D, E, F, G, t = line(row)
        # A positive combination of other strict inequalities forces
        # the signed gap to be negative when the candidate is a facet.
        # D need not have a sign because it multiplies the equality.
        assert E or F or G
        for k, q in enumerate([E, F, G]):
            if q:
                check(2 + 4 * j + k, q, 3)
        check(5 + 4 * j, t, 2)
    assert not tests
    return use

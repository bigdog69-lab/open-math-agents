"""A tetragonal conflict involving two particular neighbours.

In Cartesian fractional coordinates use diag(1,1,r), r>=2.  In the
interior under test, 0 < x <= z <= 1/8 and x < y <= 1/4.
The component along the additional metric ray uses r-2, not r.
"""

from fractions import Fraction
from math import gcd
from cubic import Poly, linear, det


def oriented(V, S, sites, flip):
    # A rigid change of coordinates for every allowed metric. No
    # assumption about normalizing the group is necessary.
    if not flip:
        return V, sites
    assert S % 2 == 0
    order = [1, 0, 2]

    def f(p):
        return [p[1], p[0], S // 2 - p[2]]

    out = {}
    for j, a in sites.items():
        b = [a[4 + 3 * i + k] * (-1 if (i == 2) != (k == 2) else 1) for i in order for k in order]
        t = [u - S // 2 * v for u, v in zip(f(a[13:]), b[2::3])]
        out[j] = a[:4] + b + t
    return list(map(f, V)), out


def clip(V, S, sites):
    """Cover x-y+2z >= 0, ignoring lower dimensional pieces."""
    t = [x - y + 2 * z for x, y, z in V]
    if min(t) >= 0:
        yield V, S, sites
    elif max(t) > 0:
        i = next(i for i, a in enumerate(t) if a > 0)
        j = next(i for i, a in enumerate(t) if a < 0)
        g = gcd(t[i], t[j])
        u, v = -t[j] // g, t[i] // g
        p = [u * x + v * y for x, y in zip(V[i], V[j])]
        m = u + v
        assert p[0] - p[1] + 2 * p[2] == 0
        B = {k: a[:13] + [m * b for b in a[13:]] for k, a in sites.items()}
        for r in (i, j):
            W = [[m * x for x in q] for q in V]
            W[r] = p
            yield from clip(W, m * S, B)


def check(V, S, H, sites, doc, identity, forms):
    assert H == [[1, 0, 0, 0, 1, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 0, 1]]
    V, sites = oriented(V, S, sites, doc["turn"])
    assert all(0 <= x <= z and 8 * z <= S and x <= y and 4 * y <= S for x, y, z in V)
    ids = doc["sites"]
    assert len(ids) == len(set(ids)) == 8
    v, b, c, d, e, w, h, k = ids

    def matrices(V, sites):
        return {i: [forms(a, p, H) for p in V] for i, a in sites.items()}

    def certify(V, S, sites, entry):
        power, terms, sgn, more = entry
        assert power in (1, 2, 3) and sgn in (-1, 0, 1)
        mat = matrices(V, sites)
        # sgn*(C-Q) at the two metric generators, multiplied by S.
        cuts = [
            [sgn * (16 * y - 16 * z - 2 * S) for x, y, z in V],
            [sgn * (S - 8 * z) for x, y, z in V],
        ]
        used = identity(mat, power, terms, cut=(cuts, more))
        assert used and used <= {v, sites[v][1]}
        return sgn

    assert certify(V, S, sites, doc["high"]) == 1
    for (W, L, B), entry in zip(clip(V, S, sites), doc["front"], strict=True):
        # May use Q-C >= 0 on these pieces, since the high case is closed.
        assert certify(W, L, B, entry) in (-1, 0)

    # Otherwise C <= Q and y-x >= 2z. Work directly with the forms
    # for the four signed determinant tests. Use variables 0..3 for the
    # tetrahedron weights and 4 for r. Polynomial identities hold on
    # the entire simplex, before specializing the signs.
    mat = matrices(V, sites)

    def positive(t):
        assert t.positive()

    def same(t, u):
        assert not t - u

    def column(i):
        a, b, c, d, e = map(linear, zip(*mat[i]))

        def div(f, D):
            return Poly((j, Fraction(v, D)) for j, v in f.items())

        return div(a, S), div(b, S), div(c, S), div(d + (r - 2) * e, S * S)

    def circuit(g, j, l, m, sign):
        G, J, L, M = map(column, (g, j, l, m))
        t, u, f, a = [sign * det(*p) for p in ((J, L, M), (G, L, M), (J, G, M), (J, L, G))]
        return t, u, f, a, t * G[3] - u * J[3] - f * L[3] - a * M[3]

    r = Poly({(4,): 1})
    O = linear([1] * 4)
    x, y, z = (linear(Fraction(a, S) for a in col) for col in zip(*V))
    for p in [x, z, y - x, O - 4 * y, O - 8 * z, O - 2 * x - 2 * y, O - 2 * y + 2 * x]:
        positive(p)
    C = O * (r - 4) + 8 * y
    Q = 8 * (r * z - y)
    E = (y - x) * (O - 8 * z) - 2 * z * O
    # When Q+8x >= 0, split on E. Both orientations imply that v
    # has strictly positive blockers but a nonnegative determinant gap.
    t, u, f, a, g = circuit(v, b, c, d, 1)
    for p in (t, u, f):
        positive(p)
    same(2 * a, (O - 2 * x - 2 * y) * E)
    same(16 * g, (O - 4 * z) * (O - 2 * x + 2 * y) * (O - 2 * x - 2 * y) * (Q + 8 * x))
    t, u, f, a, g = circuit(v, b, c, e, -1)
    for p in (t, f):
        positive(p)
    same(2 * u, (y - x - 2 * z) * (O - 2 * x - 2 * y) * O)
    same(2 * a, -(O - 2 * x - 2 * y) * E)
    same(8 * g, (y - x) * (O - 4 * z) * (O - 2 * x - 2 * y) * (Q + 8 * x))

    # Now C <= Q <= -8x. Split on the signed cofactor T.
    t, u, f, a, g = circuit(w, e, h, k, 1)
    for p in (t, u, a):
        positive(p)
    T = 4 * f
    # T >= 0. The linear term x+y-2z+8yz is nonnegative since
    # y-x >= 2z. All remaining factors are visibly nonnegative.
    M = O + 2 * x - 2 * y
    same(32 * g, ((x + y - 2 * z) * O + 8 * y * z) * (M * (-C - Q - 16 * x) + 16 * x * (O - 4 * y)))

    # T <= 0. The second coefficient u satisfies
    # 4*(1-2x-2y)*u = -T + 2x*(1-4z+16yz).
    t, u, f, a, g = circuit(w, e, c, k, -1)
    positive(a)
    same(4 * f, -T)
    same(4 * t, -T + 2 * x * O * (O + 8 * z))
    same(4 * u * (O - 2 * x - 2 * y), (-T + 2 * x * (O * (O - 4 * z) + 16 * y * z)) * O)
    # 1-3y-x = (1-4y)+(y-x) is positive.
    positive(O - 3 * y - x)
    same(
        8 * g,
        x
        * (
            2 * z * (O - 4 * y) * (-C - 8 * x)
            + (2 * z + y) * O * (-Q - 8 * x)
            + 8 * x * ((y - x) * O + 8 * z * (O - 3 * y - x))
        ),
    )
    return {v, w}

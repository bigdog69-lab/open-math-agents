"""Certified enclosures for the metric part of the neighbourhood theorem.

No floating point is used. Geometric justifications for the comparisons are
in the accompanying paper. Arithmetic on the angle and area bounds uses
Fractions, with integer square roots and outward rounding.
"""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import isqrt

from shells import elements, joined, pairs, require, template, vertices

L, H = F(4989, 10000), F(5011, 10000)
K = 10**6
W = 10**12
START = (-180000, 180000)
LIMIT = 78000
STEP = 1000


def down(x):
    return x.numerator // x.denominator


def ceil(x):
    return -down(-x)


def sqrt_low(x):
    return F(isqrt(down(x * W * W)), W)


def sqrt_high(x):
    return sqrt_low(x) + F(1, W)


def proj(x, t):
    return (t - x * x) / (1 - x * x)


def constants():
    # Rule out either tail by the area of one square, maximizing the rest.
    require(4 * L**2 / (1 + H) - 1 > F(-337, 1000))
    for u in START:
        require(8 * area(498900) + 10 * area(-2200) + 2 * area(u) < 4 * 31415926 * (W // 10**7))
    # For a square, each of its two diagonal sums and differences
    # has length in [1.28,1.54].
    require(F(128, 100) ** 2 < 2 - 2 * F(180, 1000))
    require(F(154, 100) ** 2 > 2 + 2 * F(180, 1000))
    m = F(35, 10000)
    require(2 * (H - L) / F(128, 100) < m)
    require(F(128, 100) ** 2 - 2 * m * m > F(127, 100) ** 2)
    require((F(154, 100) * m + m * m) / F(127, 100) < F(43, 10000))
    require((m * m + F(43, 10000) ** 2) / 2 < F(20, K))
    # Gram bounds for a pair with a single common neighbour.
    require(2 * L**2 - 1 > F(-5022, 10000))
    for q, t in [(L, F(LIMIT, K)), (H, -F(LIMIT, K))]:
        a, b = proj(q, 1 - q), proj(q, t)
        c = a * b - sqrt_low((1 - a * a) * (1 - b * b))
        require(H**2 + (1 - H**2) * c < F(-4925, 10000))
    # Sharpened bounds for the two vertices across a shared edge.
    a, b = F(17314, 10000), F(17327, 10000)
    p, q, r = F(5758, 10000), F(5789, 10000), F(221, 100000)
    z, w = F(8153, 10000), F(8177, 10000)
    require(a * a < 2 + 2 * L and b * b > 2 + 2 * H)
    require(p < 2 * L / b and q > 2 * H / a)
    require(r * r * (2 - 2 * H) > (H - L) ** 2)
    require(z * z < 1 - q * q - r * r and w * w > 1 - p * p)
    diff = max(2 * q - 2 * a / 3, 2 * b / 3 - 2 * p)
    require(diff**2 + 4 * r * r + (w - z) ** 2 < F(7, 1000) ** 2)
    require(2 * p * p - 1 > -F(1, 3) - F(6, 1000))
    require(2 * q * q + 2 * r * r + (w - z) ** 2 / 2 - 1 < -F(1, 3) + F(6, 1000))
    require(F(7, 1000) + F(2, 3) * F(75, 10000) + F(11, 10000) < F(14, 1000))
    # A test triple of neighbours has Gram matrix > 0.2 I.
    # Its three off-diagonal entries have magnitudes at most
    # 0.503, 0.503 and 0.078.
    x, y, z = F(503, 1000), F(78, 1000), F(8, 10)
    require(z**3 - z * (2 * x * x + y * y) - 2 * x * x * y > 0)
    require(3 * F(86, 10000) ** 2 / (2 * F(1, 5)) < F(1, 1000))


@cache
def opposite(u, upper):
    # If t is one diagonal scalar product, then the other satisfies
    # 4 L^2/(1+t)-1 <= t' <= 4 H^2/(1+t)-1+0.000020.
    q = H if upper else L
    value = K * (4 * q * q / (1 + F(u, K)) - 1)
    return ceil(value) + 20 if upper else down(value)


@cache
def adjacent(u, upper):
    # At a vertex, the two angles from squares and the two from
    # triangles sum to a full turn. Use cos(2 alpha + beta).
    q = H if upper else L
    a, b = proj(q, 1 - q), proj(q, F(u, K))
    root = (sqrt_low if upper else sqrt_high)((1 - a * a) * (1 - b * b))
    c = (2 * a * a - 1) * b - 2 * a * root
    value = K * (q * q + (1 - q * q) * c)
    return ceil(value) if upper else down(value)


@cache
def area(u):
    # Upper bound, scaled by W, for the area of a triangle
    # with pairwise scalar products L,L,u/K.
    t = F(u, K)
    x = sqrt_high((1 - t) * (1 + t - 2 * L * L)) / (1 + 2 * L + t)
    require(0 < x < F(2, 5))
    # The first omitted term has negative sign.
    return ceil(2 * W * sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(13)))


def system(g):
    # D consists of all twelve diagonals. Opposite pairs lie in
    # the same square, adjacent pairs subtend two angles at a vertex.
    D = []
    for i, j in pairs:
        if not joined(g, i, j) and (g[i] & g[j]).bit_count() == 2:
            k, m = elements(g[i] & g[j])
            if not joined(g, k, m):
                D.append((i, j))
    require(len(D) == 12)
    opp = [(e, tuple(elements(g[e[0]] & g[e[1]]))) for e in D]
    require(all((v, u) in opp for u, v in opp))
    adj = []
    for i in vertices:
        links = [e for e in D if all(joined(g, i, z) for z in e)]
        require(len(links) == 2)
        adj.extend([tuple(links), tuple(links[::-1])])
    return D, opp, adj


def refine(sys, e, lo, hi, interval):
    D, opp, adj = sys
    R = dict.fromkeys(D, interval)
    R[e] = lo, hi
    for _ in range(20):
        old = R.copy()
        for relations, fun in [(opp, opposite), (adj, adjacent)]:
            for u, v in relations:
                p, q = R[v]
                a, b = R[u]
                R[v] = max(p, fun(b, False)), min(q, fun(a, True))
                if R[v][0] > R[v][1]:
                    return None
        if old == R:
            break
    # The largest area of a triangle with two inner products L
    # occurs at third inner product 2L-1, scaled here to -2200.
    require(K * (2 * L - 1) == -2200)
    bounds = {e: 2 * area(min(b, max(a, -2200))) for e, (a, b) in R.items()}
    total = 8 * area(498900) + sum(min(bounds[u], bounds[v]) for u, v in opp if u < v)
    if total < 4 * 31415926 * (W // 10**7):
        return None
    return R


def check_diagonals(sys):
    outside = 0
    for e in sys[0]:
        for v in range(START[0], START[1], STEP):
            if -LIMIT <= v and v + STEP <= LIMIT:
                continue
            require(refine(sys, e, v, v + STEP, START) is None)
            outside += 1
    print("Outer diagonal intervals excluded", outside, flush=True)


def frame(shift):
    # Multiply columns of A by (1,sqrt(3),sqrt(6)) and divide by six.
    ring = [(6, 0, 0), (3, 3, 0), (-3, 3, 0), (-6, 0, 0), (-3, -3, 0), (3, -3, 0)]
    top = [(3, 1, 2), (-3, 1, 2), (0, -2, 2)]
    bottom = (
        [(0, 2, -2), (-3, -1, -2), (3, -1, -2)]
        if shift
        else [(3, 1, -2), (-3, 1, -2), (0, -2, -2)]
    )
    return ring + top + bottom


weights = (1, 3, 6)
axes = range(3)


def verify_frame(A, g, D):
    gram = [[sum(x[k] * y[k] * weights[k] for k in axes) for y in A] for x in A]
    for a in axes:
        for b in axes:
            require(weights[a] * sum(v[a] * v[b] for v in A) == 144 * int(a == b))
    require(all(gram[i][i] == 36 for i in vertices))
    for i, j in pairs:
        value = gram[i][j]
        shared = g[i] & g[j]
        if joined(g, i, j):
            require(value == 18)
        elif (i, j) in D:
            require(value == 0)
        elif shared.bit_count() == 1:
            # The two endpoint directions at a common vertex are
            # separated by one triangular and one square angle.
            require(value == -18)
            (k,) = elements(shared)
            require(
                any(
                    (joined(g, i, v) and tuple(sorted((j, v))) in D)
                    or (joined(g, j, v) and tuple(sorted((i, v))) in D)
                    for v in elements(g[k])
                    if v not in (i, j)
                )
            )
        elif shared.bit_count() == 2:
            require(value == -12 and joined(g, *elements(shared)))
        elif value == -36:
            # Witness the antipodal estimate with three neighbours of i.
            choices = [
                v
                for v in elements(g[i])
                if not joined(g, j, v) and (g[v] & g[j]).bit_count() == 1
            ]
            require(
                any(
                    any(e in D for e in combinations(triple, 2))
                    for triple in combinations(choices, 3)
                )
            )
        else:
            require(value == -30 and 6 <= i < 9 <= j)
            u, v = 2 * i - 12, 2 * i - 11
            require(all(joined(g, x, y) for x in (u, v) for y in (i, i + 3)))
            require(joined(g, i + 3, j) and joined(g, u, v))
            require(sorted(gram[x][j] for x in (u, v)) == [-18, 0])
    return gram


def errors(gram, R):
    # Enclose the difference G_actual - G_ideal. Return interval
    # centres and radii with both multiplied by 12 K.
    center = [[0] * 12 for _ in vertices]
    radius = [[0] * 12 for _ in vertices]
    for i, j in pairs:
        v = gram[i][j]
        if v == 18:
            a, b = -1100, 1100
        elif v == 0:
            a, b = R[i, j]
        elif v == -18:
            a, b = -2200, 7500
        elif v == -12:
            a, b = -6000, 6000
        elif v == -36:
            a, b = 0, 1000
        elif v == -30:
            # Reflect the top site in its shared edge. One equatorial
            # term gives a diagonal, the other is close to -1/2.
            terms = [R[x, j] for x in (2 * i - 12, 2 * i - 11) if (x, j) in R]
            ((p, q),) = terms
            a, b = 2 * p // 3 - 14000, -((-2 * q) // 3) + 14000
        else:
            raise ArithmeticError("unrecognized ideal inner product")
        require(a <= b)
        center[i][j] = center[j][i] = 6 * (a + b)
        radius[i][j] = radius[j][i] = 6 * (b - a)
    return center, radius


def tr(X):
    return list(zip(*X, strict=True))


def mul(A, B):
    cols = tr(B)
    return [[sum(x * y for x, y in zip(row, col, strict=True)) for col in cols] for row in A]


def ab(A):
    return [[abs(a) for a in row] for row in A]


def enclose(left, center, radius):
    middle = mul(left, center)
    err = mul(ab(left), radius)
    return [
        [abs(a) + b for a, b in zip(u, v, strict=True)]
        for u, v in zip(middle, err, strict=True)
    ]


def rownorm2(A):
    return max(sum(x * x * w for x, w in zip(row, weights, strict=True)) for row in A)


def polar_bounds(gram, A, R):
    center, radius = errors(gram, R)
    # E=(G_actual-G_ideal) X / 4
    M, N = mul(center, A), mul(radius, ab(A))
    B = [[abs(x) + r for x, r in zip(u, v, strict=True)] for u, v in zip(M, N, strict=True)]
    square_E = F(rownorm2(B), (12 * K * 24) ** 2)
    # S=X^T E / 4, bounded in Frobenius norm.
    H = enclose(tr(A), M, N)
    square_S = F(
        sum(H[i][j] ** 2 * weights[i] * weights[j] for i in axes for j in axes),
        (12 * K * 24 * 24) ** 2,
    )
    # Linear term E-X S / 2 = (I-G_ideal / 8) E
    P = [[288 * int(i == j) - gram[i][j] for j in vertices] for i in vertices]
    square_lin = F(rownorm2(enclose(P, M, N)), (12 * K * 24 * 288) ** 2)
    e, s, b = map(sqrt_high, (square_E, square_S, square_lin))
    require(s < 1)
    tail = 1 / sqrt_low(1 - s) - 1 - s / 2
    result = b + e * s / 2 + (1 + e) * tail
    return tuple(ceil(K * x) for x in (e, s, b, result))


def run(shift):
    g = template(shift)
    sys = system(g)
    A = frame(shift)
    G = verify_frame(A, g, sys[0])
    check_diagonals(sys)
    results = []
    for v in range(-LIMIT, LIMIT, STEP):
        box = refine(sys, sys[0][0], v, v + STEP, (-LIMIT, LIMIT))
        if box is None:
            continue
        results.append(polar_bounds(G, A, box))
    maxima = tuple(map(max, zip(*results, strict=True)))
    print(
        "FCC" if shift else "HCP",
        "boxes checked",
        len(results),
        "bounds on E, S, linear term and position error in millionths",
        maxima,
        flush=True,
    )
    require(maxima[3] < (49000 if shift else 69000))


if __name__ == "__main__":
    constants()
    run(1)
    run(0)
    print("Metric enclosures passed.")

"""Area bounds for the exceptional face counts. Only integer operations."""

from math import isqrt

from shells import require

A = 10000
L, H = 4989, 5011
B = 10**10


def triangle(low_u, high_u, low_v, high_v):
    # Upper bound for the tangent of half the unsigned area of
    # a triangle with dot products u, v, L, scaled by B.
    def absmin(x, y):
        return max(0, x, -y)

    u = absmin(low_u, high_u)
    v = absmin(low_v, high_v)
    p = max(x * y for x in (low_u, high_u) for y in (low_v, high_v))
    delta = A**3 + 2 * p * L - A * (L * L + u * u + v * v)
    den = A + L + low_u + low_v
    require(den > 0)
    # Clamping at zero permits evaluating outside the feasible set.
    return 1 + isqrt(max(0, delta) * B**2 // (A * den * den))


def outer(span):
    # The maximum for the third dot product occurs at 2L-1.
    a, b = span
    t = min(b, max(a, 2 * L - A))
    return triangle(L, L, t, t)


def fan(x, y):
    global boxes
    boxes += 1
    # The three unsigned fan angles here are HALF solid angles.
    u, v, w = outer(x), outer(y), triangle(*x, *y)
    real = B**3 - B * (u * v + u * w + v * w)
    imag = B * B * (u + v + w) - u * v * w
    if real > 0 and 5 * imag < 21 * real:
        return
    if x[1] - x[0] < y[1] - y[0]:
        x, y = y, x
    a, b = x
    require(a + 1 < b)
    c = (a + b) // 2
    fan((a, c), y)
    fan((c, b), y)


def areas():
    global boxes
    # atan(21/5) = pi/2 - atan(5/21) < 1.34.
    from fractions import Fraction as F

    require(F(31415927, 2 * 10**7) - F(5, 21) + F(5, 21) ** 3 / 3 < F(134, 100))
    require(2 * L**2 - A * A > -5022 * A)
    require(5022**2 < L * A)
    boxes = 0
    fan((-5022, H), (-5022, H))
    print("Pentagon boxes", boxes, flush=True)
    # Lower bound >0.54 for an equilateral or nearly equilateral face.
    require(1 + 2 * F(H, A) ** 3 - 3 * F(H, A) ** 2 > F(28, 100) ** 2 * (1 + 3 * F(H, A)) ** 2)
    require(2 * (F(28, 100) - F(28, 100) ** 3 / 3) > F(54, 100))
    # Area upper bounds are in thousandths.
    from metric import area, W

    require(area(498900) * 1000 < 553 * W)
    require(2 * area(-2200) * 1000 < 1364 * W)
    for t, q, p in [(5, 3, 1), (6, 1, 2), (6, 6, 0), (8, 2, 2)]:
        require(540 * t > 2680)
        require(553 * t + 1364 * q + 2680 * p < 12566)


if __name__ == "__main__":
    areas()
    print("All face bounds passed.")

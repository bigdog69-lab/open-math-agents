"""Derive ordinary, half-block and seam entries by permutations of local rows
and columns and compare with the proposed phased transfer. Use Python 3.10+
and python-flint. No numerical approximation is involved.
"""

from boundary import U, K, D
from boundary import J as new
from basis import T
from itertools import permutations, product

if not __debug__:
    raise RuntimeError("Assertions are required")


def state(h):
    # Return I, J, and exponent of the multiplier i.
    if h < 8:
        k = {p for p in range(3) if h & (4 >> p)}
        return k, k, 0
    f = h >= 14
    t = (h - 8) % 6
    a, b, c, phase = [(0, 1, 2, 3), (1, 2, 0, 1), (0, 2, 1, 0)][t // 2]
    if f:
        a, b = b, a
    both = {c} if t % 2 else set()
    return {a} | both, {b} | both, phase


def parity(seq):
    return sum(a > b for j, a in enumerate(seq) for b in seq[j + 1 :]) % 2


def minor(source, dest, bend):
    I, J, h = state(source)
    IU, IV, k = state(dest)
    U = {2 - j for j in IU}
    V = {2 - j for j in IV}
    if I & U or J & V:
        return {}
    L = sorted({0, 1, 2} - I - U)
    R = sorted({0, 1, 2} - J - V)
    p = parity(sorted(I) + L + sorted(U)) + parity(sorted(J) + R + sorted(V))
    assert len(L) == len(R)
    y = {}
    for v in permutations(R):
        phase = 2 * (p + parity(v)) + k - h
        power = flux = load = 0
        for i, j in zip(L, v):
            if i == j:
                power += 1
                if bend and i == 2:
                    break
                if bend and i == 0:
                    load += 1
            elif {i, j} == {0, 1}:
                phase += 1
                flux += j - i
            else:
                break
        else:
            key = (power, flux, phase % 2, 0)
            y[key] = y.get(key, 0) + (-1) ** ((phase % 4) // 2)
            if load:
                assert load == 1
                key = (power - 1, flux, phase % 2, 1)
                y[key] = y.get(key, 0) + (-1) ** ((phase % 4) // 2)
    return {k: t for k, t in y.items() if t}


Q = [0] * 8 + [1, 1, 0, 0, 1, 1] + [-1, -1, 0, 0, -1, -1]
R = [0] * 8 + [0, 0, 1, 1, 1, 1] + [0, 0, -1, -1, -1, -1]
count = 0
assert len({(tuple(sorted(a)), tuple(sorted(b))) for a, b, h in map(state, range(20))}) == 20
for bend, i, j in product((False, True), range(20), range(20)):
    genuine = minor(j, i, bend)
    expected = {
        (d, R[i] - Q[j], 0, b): int(t)
        for b, L in enumerate([U, K] if bend else [T])
        for d, t in enumerate(L[i][j])
        if t
    }
    assert genuine == expected, (i, j, genuine, expected)
    if genuine:
        assert Q[i] == R[j]
        count += 1
print("PASS all 800 ordinary / half-block entries,", count, "nonzero")
for h in range(20):
    # After an ordinary step the coordinate has reflected the outgoing
    # sets. At a same-rail seam undo this reflection for the next step.
    I, J, b = state(h)
    A, B, c = state(new[h])
    assert A == {2 - i for i in I} and B == {2 - j for j in J}
    degree = int(0 in A) + int(0 in B)
    assert degree == D[new[h]]
    signs = degree + int(2 in A) + int(2 in B)
    assert (c - b + 2 * signs) % 4 == 0
print("PASS 20 seam signs, state permutations and degrees")

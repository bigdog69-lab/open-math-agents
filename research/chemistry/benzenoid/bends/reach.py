"""Exact cone and strict-positivity checks for paths with separated bends.
An index of 6 denotes any distance >= 6. E is an end and C is a completed bend.
"""

from basis import I, T, Poly, matvec, u, unit, nonneg, cap_rays, conj
from boundary import U, D, K, cap, seam, add, check, trim, M


def vector(*x):
    assert len(x) == 14
    return [t if isinstance(t, Poly) else Poly(t) for t in (x + x[8:])]


def cone():
    # N0,N2,N4,N5,N6,C0 each free, also u N0 + N1
    b = [unit(i) for i in (0, 2, 4, 5, 6, 8)]
    b.append(vector(u, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))
    # G=E1=2, with N7 between 1 and 2.
    b.extend(vector(0, 0, 0, 0, 2, 0, 0, n, 0, 0, 0, 2, 0, 0) for n in (1, 2))
    # Doubled tuples. The lower bound on E=E0 has one slack ray.
    for a in (1, 2):
        for f, z, w, slack in [(0, 0, 0, 2), (1, 0, 0, 0), (2, 3, 0, 0), (u, 0, 1, 0)]:
            e = 2 * u * z + (4 + 2 * u * u) * w + u * f + slack
            Y = 2 * u * e + f
            b.append(
                vector(
                    2 * e + u * Y,
                    Y,
                    0,
                    a * e,
                    0,
                    0,
                    0,
                    0,
                    2 * (u * f + w),
                    2 * f,
                    2 * e,
                    0,
                    2 * z,
                    2 * w,
                )
            )
    assert len(b) == 17
    return b


def inside(v):
    check(v)
    X, Y, _, A, B, _, _, N, C, F, E, G, Z, W = v[:14]
    for t in [
        X - E - u * Y,
        2 * Y - 2 * u * E - F,
        2 * A - E,
        E - A,
        B - G,
        2 * N - G,
        G - N,
        C - u * F - W,
        3 * (F - u * W) - 2 * Z,
        E - 2 * u * Z - (4 + 2 * u * u) * W - u * F,
    ]:
        assert nonneg(t), t


def levels(base):
    L = [base]
    for j in range(1, 6):
        L.append([matvec(T, v) for v in L[-1]])
    long = [unit(i) for i in range(14)]
    for j in range(6):
        long = [matvec(T, v) for v in long]
    assert all(all(r) for r in long)
    L.append(long)
    for layer in L:
        for v in layer:
            assert any(v)
            check(v)
    return L


def unique(L):
    return list({trim(v): v for v in L if any(v)}.values())


C = levels(cone())
E = levels(cap_rays()[:-1])
for v in C[0]:
    inside(v)
blocks = unique(v for part in C[2:] + E[4:] for v in part)


def verify():
    for v in blocks:
        assert all(nonneg(s) for s in matvec(U, v))
        a, b, c, d = seam(v)
        assert all(not c[i] or all(nonneg(t) for t in M[i]) for i in I)
        outputs = cap(v)
        for y in outputs:
            inside(y)
        assert all(outputs[1])
        for j in range(6):
            for x in outputs:
                check(x)
            assert all(outputs[1])
            outputs = [matvec(T, x) for x in outputs]
    assert len(blocks) == 91
    return len(blocks)

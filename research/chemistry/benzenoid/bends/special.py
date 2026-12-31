"""Three smaller covers of the output of a bend. Structural tests only."""

from reach import (
    E,
    C,
    vector,
    matvec,
    unit,
    T,
    u,
    nonneg,
    blocks,
    cap,
    check,
    unique,
    seam,
    add,
)


def v(a=0, b=0, e=0, f=0, g=0, m=0, n=0, z=0, w=0):
    Y = u * e + a
    L = u * g + b
    return vector(
        e + u * Y + m,
        Y,
        u * (e - m),
        e - m,
        g + u * L + n,
        L,
        u * (g - n),
        g - n,
        u * f + w,
        f,
        e,
        g,
        z,
        w,
    )


def data(r):
    X, Y, H, A, B, L, R, N, C, F, E, G, Z, W = r[:14]
    a, b, m, n = Y - u * E, L - u * G, E - A, G - N
    assert r == v(a, b, E, F, G, m, n, Z, W)
    return a, b, E, F, G, m, n, Z, W


loose = [unit(i) for i in (0, 2, 4, 6, 8)]
basic = [v(b=1), v(g=1), v(g=2, n=1)] + loose


def cover1():
    out = basic + [v(a=1), v(1, f=2), v(1, e=6 * u, f=2, z=3)]
    out += [
        v(e=2),
        v(e=2, m=1),
        v(1, e=6 * u, f=2, z=3, m=3 * u),
        v(u, e=10, f=2 * u, m=4, w=2),
    ]
    return out


def cover2():
    out = basic + [v(a=1)]
    for high in (False, True):
        for f, z, w, slack in [(0, 0, 0, 2), (2, 0, 0, 0), (20, 30, 0, 0), (2 * u, 0, 2, 0)]:
            e = slack + 2 * u * z + (4 + 2 * u * u) * w + u * f
            m = e // 2 if high else 0
            extra = 6 * z // 5
            out.append(v(a=(f + extra) // 2, e=e, m=m, f=f, w=w, z=z))
            if z:
                for n in (0, extra // 2):
                    out.append(v(a=f // 2, e=e, m=m, f=f, w=w, z=z, g=extra, n=n))
    return out


def cover3():
    out = basic[:]
    for high in (False, True):
        for f, z, w, a, slack in [
            (0, 0, 0, 0, 2),
            (4, 0, 0, 2, 0),
            (4, 6, 0, 2, 0),
            (4 * u, 0, 4, 2 * u, 0),
            (0, 0, 0, 2, 0),
        ]:
            e = slack + 2 * u * z + (3 + 2 * u * u) * w + u * a
            m = e // 2 if high else 0
            out.append(v(a=a, e=e, f=f, m=m, z=z, w=w))
    out.extend([v(8, 5 * u, 15 * u, 5, z=5), v(2, u, 3 * u, 1, z=1)])
    return out


def verify_special():
    for q in blocks:
        for i, r in enumerate(cap(q)):
            if i in (2, 3, 5):
                assert all(not val or j in [0, 2, 4, 6, 8, 14] for j, val in enumerate(r))
                continue
            a, b, e, f, g, m, n, z, w = data(r)
            tests = [a, b, m, n, g - 2 * n, e - 2 * m, 3 * (f - u * w) - 2 * z, 2 * a - f]
            tests += [e - 5 * w - 2 * u * z, m - 2 * w, e - 2 * m - w]
            tests += [e - 2 * u * z - (4 + 2 * u * u) * w - u * f, 5 * (2 * a + g - f) - 6 * z]
            if i == 4:
                assert not w and not n and not m and z == f
                tests += [5 * a - 8 * f, b - u * f, e - 3 * u * f, e - u * (a + f)]
            else:
                tests.append(e - 2 * u * z - (3 + 2 * u * u) * w - u * a)
            assert all(nonneg(s) for s in tests), (
                i,
                [j for j, t in enumerate(tests) if not nonneg(t)],
            )


def advance(rays, k):
    for j in range(k):
        rays = [matvec(T, r) for r in rays]
    return rays


p1 = advance(cover1(), 1)
p2 = advance(cover2(), 2)
p3 = advance(cover3(), 3)
q2 = advance(cover3(), 2)
for L in [p1, p2, p3, q2]:
    for r in L:
        assert all(nonneg(t) for t in r)


def junction(L):
    out = []
    for r in L:
        a, b, c, d = seam(r)
        out.extend([a, add(a, b), d])
    return unique(out)


s2 = junction(q2)
s3 = junction(unique(x for layer in C[3:] + E[4:] for x in layer))

assert [len(a) for a in (p1, p2, p3, q2, s2, s3)] == [15, 21, 20, 20, 60, 222]

if __name__ == "__main__":
    from reach import verify

    print("Verified", verify(), "block inputs", flush=True)
    verify_special()
    print("Covers and seams", *map(len, (p1, p2, p3, q2, s2, s3)))

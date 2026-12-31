"""Alternative cover at the end of a strand, for a bend followed by two singles."""

from steps import verify2
from boundary import mid
from basis import nonneg
from special import advance, s2
from reach import unit, vector, u


def ends():
    b = [unit(i) for i in (0, 1, 2, 4, 5, 6, 7, 8, 11)]

    def comp(p=0, c=0, f=0, z=0, w=0):
        h = u * p
        return vector(
            u * h + p + 2 * c + u * f, u * p + f, h, p, 0, 0, 0, 0, u * f + w, f, p + c, 0, z, w
        )

    # The slacks p-2ur and c-W, followed by Z and W, where r=Z+uW.
    b += [comp(p=1), comp(c=1), comp(2 * u, 0, 1, 1, 0), comp(2 * u * u, 1, u, 0, 1)]
    for j in (9, 10, 12):
        b[j] = [x * 9 for x in b[j]]
        b[j][0] += 12 if j != 9 else -4
    return b


def extra():
    count = 0
    for k in [3, 4]:
        for i, p in enumerate(advance(ends(), k)):
            assert all(nonneg(t) for t in p)
            for j, q in enumerate(s2):
                try:
                    rank = verify2(mid(p, q))
                except (ValueError, AssertionError) as ex:
                    print("FAILED", k, i, j, ex, flush=True)
                    raise
                print(k, i, j, rank, flush=True)
                count += 1
    assert count == 1560
    print("Verified", count, "additional short end pairs.")


if __name__ == "__main__":
    extra()

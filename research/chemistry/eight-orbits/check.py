"""Signed quotient test for cubic polycirculant nut graphs.

Uses Python 3 and the standard library. All computations are exact.
The enumeration may represent a switching class more than once.
Run without -O. The optional --nine extends the positive controls.
"""
from itertools import product
import sys


def determinant(matrix):
    """Bareiss elimination with row pivoting."""
    b = [row[:] for row in matrix]
    n = len(b)
    sign, divisor = 1, 1
    for k in range(n - 1):
        if not b[k][k]:
            j = next((j for j in range(k + 1, n) if b[j][k]), None)
            if j is None:
                return 0
            b[k], b[j] = b[j], b[k]
            sign = -sign
        pivot = b[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                value = pivot * b[i][j] - b[i][k] * b[k][j]
                b[i][j], remainder = divmod(value, divisor)
                assert remainder == 0
        divisor = pivot
    return sign * b[-1][-1]


def all_minors_nonzero(matrix):
    """Test only the principal minors of codimension one."""
    for i in range(len(matrix)):
        minor = [r[:i] + r[i + 1:] for r in matrix[:i] + matrix[i + 1:]]
        if determinant(minor) == 0:
            return False
    return True


def absolute_matrices(n):
    """Label vertices when first seen, beginning with vertex 0.

    Vertices [0, k) are already seen. In the current row i we try
    every allowed weight to later seen vertices, then a nonincreasing
    sequence of positive weights to freshly discovered vertices.
    """
    a = [[0] * n for _ in range(n)]
    left = [3] * n

    def row(i, k):
        if i == n:
            assert all(sum(r) == 3 for r in a)
            yield [r[:] for r in a]
            return
        if i == k:
            return  # a proper union of connected components

        def fill(j, need):
            if need == 0:
                yield from row(i + 1, max(j, k))
                return
            if j == n:
                return
            lo = 0 if j < k else 1
            hi = min(need, left[j], 2)
            if j > k:
                hi = min(hi, a[i][j - 1])
            for v in range(lo, hi + 1):
                left[j] -= v
                a[i][j] = a[j][i] = v
                yield from fill(j + 1, need - v)
                left[j] += v
                a[i][j] = a[j][i] = 0

        for d in range(min(2, left[i]) + 1):
            a[i][i] = d
            yield from fill(i + 1, left[i] - d)
            a[i][i] = 0

    yield from row(0, 1)


def signings(a):
    """First-discovery edges are positive after switching.
    All single diagonals have been normalized to +1.
    """
    n = len(a)
    free = []
    for i in range(n):
        if a[i][i] == 2:
            free.append((i, i))
        for j in range(i + 1, n):
            if a[i][j] and any(a[t][j] for t in range(i)):
                free.append((i, j))
    b = [r[:] for r in a]
    for signs in product((1, -1), repeat=len(free)):
        for (i, j), s in zip(free, signs):
            b[i][j] = b[j][i] = s * a[i][j]
        yield b


def control():
    """Positive control using a genuine cubic 3-circulant nut graph."""
    a = [[0] * 18 for _ in range(18)]
    for i in range(6):
        for v, w in [(i, 6 + i), (i, 6 + (i + 2) % 6),
                     (i, 12 + i), (6 + i, 12 + (i + 2) % 6),
                     (12 + i, 12 + (i + 3) % 6)]:
            a[v][w] = a[w][v] = 1
    shift = [6 * (i // 6) + (i + 1) % 6 for i in range(18)]
    assert all(not a[i][i] and sum(a[i]) == 3 for i in range(18))
    assert all(a[i][j] == a[shift[i]][shift[j]]
               for i in range(18) for j in range(18))
    reached = {0}
    for _ in range(17):
        reached |= {j for i in reached for j in range(18) if a[i][j]}
    assert len(reached) == 18
    assert determinant(a) == 0 and all_minors_nonzero(a)
    q = [[sum(a[6 * i][6 * j:6 * j + 6]) for j in range(3)] for i in range(3)]
    assert q == [[0, 2, 1], [2, 0, 1], [1, 1, 1]]
    assert any(b == q for base in absolute_matrices(3) for b in signings(base))
    print("Positive control passed for 18 vertices and three orbits.")

    # A deliberately invalid case. The two single diagonal signs differ.
    bad = [[0,1,1,1,0,0,0,0], [1,0,0,0,1,1,0,0],
           [1,0,0,0,0,0,1,1], [1,0,0,0,0,0,0,2],
           [0,1,0,0,1,0,-1,0], [0,1,0,0,0,-2,0,0],
           [0,0,1,0,-1,0,-1,0], [0,0,1,2,0,0,0,0]]
    assert determinant(bad) == 0 and all_minors_nonzero(bad)
    assert all(sum(map(abs, r)) == 3 for r in bad)
    assert all(bad[i][j] == bad[j][i] for i in range(8) for j in range(8))
    print("Mixed single signs pass the matrix test, as expected.")


def enumerate_size(n):
    base = total = singular = passed = 0
    for a in absolute_matrices(n):
        base += 1
        for b in signings(a):
            total += 1
            if determinant(b) == 0:
                singular += 1
                if all_minors_nonzero(b):
                    passed += 1
    print(n, base, total, singular, passed, flush=True)
    return base, total, passed


expected = {
    3: (8, 20, 4), 4: (35, 126, 0), 5: (144, 641, 0),
    6: (627, 3629, 293), 7: (2796, 20458, 30),
    8: (12937, 122468, 0), 9: (61640, 748659, 17719),
}
if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    control()
    print("orbits absolute signed singular passing")
    for n in range(3, 10 if "--nine" in sys.argv else 9):
        assert enumerate_size(n) == expected[n]

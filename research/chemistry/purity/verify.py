"""Verify a joint three-copy certificate with integers. Standard Python only.

Use the unreduced variables U(x,y,j), indexed by the Johnson eigenspace
j rather than the distance from its last eigenspace. The diagonal occupied
by a determinant is j = N-x-y. See the companion derivation for the proof
that actual antisymmetric tensors satisfy these linear constraints.
"""
import json
import sys
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb
from pathlib import Path


def require(test, where):
    if not test:
        raise ValueError(where)


@cache
def eigen(p, q, j, b):
    """(-1)^b times the distance-b adjacency eigenvalue on p-subsets of p+q."""
    require(0 <= j <= min(p, q) and 0 <= b <= min(p, q), "invalid distance or degree")
    return sum((-1)**(b-t) * comb(j, t) * comb(p-j, b-t) * comb(q-j, b-t)
               for t in range(min(b, j)+1))


def verify(path):
    data = json.loads(Path(path).read_text())
    n, k, scale = data["n"], data["k"], int(data["D"])
    require(type(n) == type(k) == int and 1 <= k < n and scale > 0, "target")
    parity = data["parity"]
    require(type(parity) == bool, "parity flag")
    eqs = Counter()
    result = Counter()
    norm = scale * comb(n, k)
    tangencies = Counter()

    def M(r, a, b, factor):
        """Add factor times the (a,b) moment at anchor r."""
        x, y = sorted((r, a))
        require(min(r, a, b) >= 0 and x + y <= n and y + b <= n, (r, a, b))
        for j in range(n-y+1):
            if parity and x == y and j % 2 != n % 2:
                continue
            result[x, y, j] += factor * comb(n-r, a) * eigen(n-x, n-y, j, b)

    # C(n,k) * (1 - f_k), with the unit mass introduced last.
    M(0, 0, k, -scale)
    for r, a, b, weight in data["coeffs"]:
        w = int(weight)
        if r == "iq":
            require(b == 0 and 1 <= a < n and w >= 0, "sign of tangent")
            tangencies[a] += w
            size = comb(n, a)
            # 2*C(n,a)*f_a - C(n,a) - C(n,a)*U(a,n-a,0) <= 0.
            M(0, 0, a, 2*w)
            norm -= size*w
            result[min(a, n-a), max(a, n-a), 0] -= size*w
            eqs[a, 0, n-a] -= size*w
            eqs[0, 0, a] -= w
        else:
            require(all(type(x) == int for x in (r, a, b)), "indices")
            require(0 <= r < n and 0 <= a < b <= n-r and a+b <= n, "distance")
            # Unpack one skew coefficient and two entries in the zeroth row.
            eqs[r, a, b] += w
            eqs[r, 0, a] += w*eigen(n-r, n-a, n-r-a, b)
            eqs[r, 0, b] -= w*eigen(n-r, n-b, n-r-b, a)

    M(0, 0, 0, norm)
    for (r, a, b), v in eqs.items():
        M(r, a, b, v)
        M(r, b, a, -v)
    require(all(v >= 0 for v in result.values()), min(result.items(), key=lambda item: item[1]))
    require(all(v == 0 for (x, y, j), v in result.items() if x+y+j == n), "determinant check")
    # Compute a stability constant directly from row (0,0).
    gap = min(Fraction(n*result[0, 0, n-i], scale*comb(n, k)*i*(i+1))
              for i in range(1, n+1) if not parity or i % 2 == 0)
    if (n, k) in ((32, 16), (34, 17)):
        require(gap >= Fraction(1, 20000), "quantitative estimate")
    print(f"{Path(path).name}   N={n}, k={k}, {len(tangencies)} tangents, "
          f"{sum(v > 0 for v in result.values())} strictly positive coefficients, "
          f"1-f_k >= ({gap}) (1-f_1)")
    return n, k, gap


if __name__ == "__main__":
    for filename in sys.argv[1:]:
        verify(filename)

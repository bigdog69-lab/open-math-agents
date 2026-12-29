"""Optional independent sign check using python-flint (tested with 0.9.0).
Substitute parameters first. In C set x = a*b, in A and B set x = 1.
Compute all determinants by the permutation formula.
"""
from itertools import permutations
from flint import fmpz_mpoly_ctx

if not __debug__:
    raise RuntimeError("Run without -O so all checks execute.")

ring = fmpz_mpoly_ctx.get(("p", "q", "t", "h", "y", "z"))
p, q, t, h, y, z = ring.gens()
one = ring.constant(1)
orders = [(perm, (-1)**sum(k > j for i, k in enumerate(perm) for j in perm[i+1:]))
          for perm in permutations(range(6))]


def det(rows):
    total = ring.constant(0)
    for perm, sign in orders:
        term = one
        for row, j in zip(rows, perm):
            if not row[j]:
                break
            term = term * row[j]
        else:
            total += term * sign
    return total


def check(name, e, a, b, c, x, ux, vx, indices, wanted):
    # Coordinates of each entry of indices are the powers of y and z.
    Y, Z = y-ux, z-vx
    A = Y**2 - e*(a+b+c)*Y*x + (a*b+a*c+b*c)*x**2 - e*a*b*c*Z*x
    B = a*b*c*Z**2 - e*(a*b+a*c+b*c)*Z*x + (a+b+c)*x**2 - e*Y*x
    C = Y*Z - x**2
    M = []
    for j, k in indices:
        row = []
        for col in (A**2, A*B, A*C, B**2, B*C, C**2):
            row.append(ring.from_dict({m[:4]+(0, 0): n for m, n in col.to_dict().items()
                                       if m[4:] == (j, k)}))
        M.append(row)
    for i in range(7):
        f = wanted * (-1)**(i+1) * det(M[:i]+M[i+1:])
        assert f and min(f.coeffs()) > 0
        if name == "C":
            assert any(m[3] == 0 for m in f.monoms())
    print(name, "passed")


check("A", 1, p, q, t, one, one, 1+h,
      [(0,0), (4,0), (1,0), (0,1), (3,1), (1,3), (2,2)], 1)
check("B", -1, one, 1+p, 1+p+q, one, 1+p+q+t, 1+h,
      [(0,0), (4,0), (1,0), (3,0), (0,3), (1,3), (2,0)], -1)
g = (1+p)*(1+q)
check("C", 1, 1+p, 1+q, 1+t, g, -g, h-1,
      [(0,4), (0,1), (3,0), (3,1), (0,3), (1,3), (0,2)], 1)

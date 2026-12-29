"""Validate the two quadratic equilibrium examples. Python 3.9+, no packages."""
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("Run without -O so all checks execute.")


def read(name, d):
    data = json.loads(Path(__file__).with_name(name).read_text())
    assert data['species'] == ['X'+str(i) for i in range(d)]
    edges = {}
    directions = set()
    for record in data['reactions']:
        s, t = map(tuple, (record['source'], record['target']))
        k = record['rate']
        assert type(k) is int and k > 0
        assert s != t and (s, t) not in edges
        for v in (s, t):
            assert len(v) == d and sum(v) <= 2
            assert all(type(i) is int and i >= 0 for i in v)
        edges[s, t] = k
        directions.add(tuple(b-a for a, b in zip(s, t)))
    assert all((t, s) in edges for s, t in edges)
    for i in range(d):
        assert tuple(int(i == j) for j in range(d)) in directions
    print(name, len(edges), "directed reactions, all reversed, maximum degree <= 2, rank", d)
    return data, edges


def multiply(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            r[i+j] += u*v
    return r


def polynomial_curve():
    data, edges = read('answer.json', 6)
    D, N = data['curve']['denominator'], data['curve']['numerators']
    assert len(N) == 6
    for poly in [D]+N:
        assert all(type(i) is int for i in poly)
        a, b, c = poly
        assert c > 0 and b*b < 4*a*c
    # Positive denominator, and the first component differs at t = 0 and 1.
    assert N[0][0]*sum(D) != sum(N[0])*D[0]
    # Multiply each mass-action rate by the common denominator squared.
    F = [[0]*5 for i in range(6)]
    for (s, t), k in edges.items():
        factors = [N[i] for i, n in enumerate(s) for _ in range(n)] + [D]*(2-sum(s))
        rate = multiply(*factors)
        for i in range(6):
            for j, c in enumerate(rate):
                F[i][j] += k*(t[i]-s[i])*c
    assert all(not any(row) for row in F)
    print("Six positive rational functions for every real parameter.")
    print("Nonconstant. All 30 coefficients of the cleared velocities vanish.")


def four_species():
    data, edges = read('four.json', 4)
    assert data['constraints'] == {'sum': 8, 'pairs': [[0, 1, 3], [2, 3, 3]]}
    # Compare the three coefficient levels of each of the four rates.
    for i in range(4):
        actual = {}
        for (s, t), k in edges.items():
            m = tuple(j for j, n in enumerate(s) for _ in range(n))
            actual[m] = actual.get(m, 0) + (t[i]-s[i])*k
        # 3 - x_i*x_mate + x_i*(8 - sum(x))
        expected = {(): 3, (i,): 8}
        for j in range(4):
            expected[tuple(sorted((i, j)))] = -2 if j == (i ^ 1) else -1
        assert {m: c for m, c in actual.items() if c} == expected
    # If 7/2 < a < 9/2, then both a and 8-a are > sqrt(12).
    assert 7+9 == 2*8 and 7**2 > 4*12
    print("Four equations have the stated pair-product and total-sum form.")
    print("Both positive-root discriminants stay strictly positive on (7/2, 9/2).")


if __name__ == "__main__":
    polynomial_curve()
    four_species()

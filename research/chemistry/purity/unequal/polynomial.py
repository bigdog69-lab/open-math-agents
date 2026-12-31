"""Direct power-coefficient check using python-flint. No numerical optimization."""
import json, sys
from pathlib import Path
from math import comb, factorial
from flint import fmpz_poly as Poly


def inspect(path, margin):
    mode, k, a = path.stem.split('-')
    k, a = int(k), int(a)
    assert mode in ('from', 'point') and k <= a
    data = json.loads(path.read_text())
    assert all(all(type(x) is int for x in t) for t in data)
    assert len(data) == 1 + comb(k, 2)
    d = factorial(k)
    x = Poly([0, int(mode == 'from')])
    D = d * Poly(data[0])
    assert D[0] >= d and min(D) >= 0
    # U[c,i,b] = k! * V_ci(b). Build one generating series in b
    # per (c,i), with a falling factorial for each r.
    s = range(k+1)
    U = {}
    for c in s:
        for i in s:
            row = [Poly() for _ in s]
            falling = Poly([1])
            for r in range(i+1):
                term = ((-1)**r * comb(i, r) * (d // factorial(r))) * falling
                for h in range(k-i+1):
                    row[h+r] += comb(k-i, h)*term
                falling *= x+(a-c+i-r)
            U[c, i] = row
    # Work with d times the skew matrix, including the reconstructed
    # zeroth column, so all coefficients are integers.
    L = [[Poly() for b in s] for c in s]
    values = iter(data[1:])
    for b in range(2, k+1):
        for c in range(1, b):
            L[c][b] = d*Poly(next(values))
            L[b][c] = -L[c][b]
    for c in range(1, k+1):
        z = D if c == k else Poly()
        for b in range(1, k+1):
            z -= Poly([int(y // d) for y in L[c][b]])*U[c, c][b]
        L[c][0], L[0][c] = z, -z
    assert all(L[c][b] == -L[b][c] for c in s for b in s)
    count = 0
    for c in s:
        for i in s:
            v = D*(d if c == 0 else -d if c == k == i else 0)
            for b in s:
                v += L[c][b]*U[c, i][b]
            if c == 0 and margin:
                v = margin*v - d*i*(x+(a+i+1))*D
            if c == i:
                assert v == 0
            assert min(v, default=0) >= 0, (path, c, i)
            count += sum(y > 0 for y in v)
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    root = Path(__file__).resolve().parent/'data'
    targets = {'from-13-16.json': 0}
    for k, a in [[14,17],[15,18],[16,19],[17,21],[18,23],[19,24],[20,25],[21,28],[22,30],[23,33],[24,37],[25,41],[26,60],[27,74],[28,73],[29,72],[30,71]]:
        targets['from-%d-%d.json' % (k, a)] = 1000
        for b in range(k+2, a):
            targets['point-%d-%d.json' % (k, b)] = 1000
    assert set(targets) == {p.name for p in root.iterdir()}
    for name in sorted(targets):
        count = inspect(root/name, targets[name])
        print('PASS', name, 'positive coefficients', count, flush=True)
    print('All polynomial checks passed.')

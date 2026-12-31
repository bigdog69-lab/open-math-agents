"""Check the integer certificates using forward differences only."""
import json
import hashlib
from pathlib import Path
from math import comb
from functools import lru_cache

def at(p, t):
    x = 0
    for y in reversed(p):
        x = t*x + y
    return x

def rows(k, a, polys, t, den):
    # Use the formula for V directly at a + t. Reconstruct the zeroth
    # row and column so that all remaining diagonal constraints vanish.
    @lru_cache(None)
    def choose(n, r):
        return comb(n, r)

    def V(c, i, b):
        return sum((-1)**r * choose(i, r) * choose(a+t-c+i, r) *
                   choose(k-i, b-r) for r in range(min(i, b)+1))

    D = at(polys[0], t)
    assert D > 0
    s = range(k+1)
    L = [[0 for i in s] for c in s]
    for b in range(2, k+1):
        for c in range(1, b):
            L[c][b] = at(polys[c + (b-1)*(b-2)//2], t)
            L[b][c] = -L[c][b]
    for c in range(1, k+1):
        L[c][0] = D*(c == k) - sum(L[c][b]*V(c, c, b) for b in range(1, k+1))
        L[0][c] = -L[c][0]
    assert all(L[i][j] == -L[j][i] for i in s for j in s)
    values = [D-1]
    for c in s:
        for i in s:
            r = D*((c == 0) - (c == k == i)) + sum(L[c][b]*V(c, i, b) for b in s)
            if c == 0 and den:
                r = den*r - i*(a+t+i+1)*D
            values.append(r)
    return values

def verify(k, a, name, den=0, point=False):
    assert __debug__, "Run this checker without -O"
    polys = json.loads(Path(name).read_text())
    assert len(polys) == 1+k*(k-1)//2
    assert all(isinstance(p, list) and all(type(z) is int for z in p) for p in polys)
    h = max(map(len, polys))-1
    assert h >= 0 and a >= k
    # deg V <= k, deg L <= h+k after reconstruction, deg R <= h+2*k.
    m = 0 if point else h+2*k
    data = [rows(k, a, polys, t, den) for t in range(m+1)]
    nonzero = 0
    for r in range(m+1):
        for j, v in enumerate(data[0]):
            assert v >= 0, (name, r, j, v)
            if j and (j-1) % (k+2) == 0:
                assert v == 0
            nonzero += int(v > 0)
        data = [[v-u for u, v in zip(lo, hi)] for lo, hi in zip(data, data[1:])]
    print('PASS', k, a, 'only' if point else 'onward', 'degree', h, 'tested', m+1,
          'positive', nonzero, flush=True)


def certify(root):
    """Cover each smaller side at all complementary sizes at least k+2."""
    files = {}
    def check(k, a, den=0, single=False):
        name = ('point' if single else 'from') + f'-{k}-{a}.json'
        path = root / name
        files[name] = hashlib.sha256(path.read_bytes()).hexdigest()
        verify(k, a, path, den, single)
    check(13, 16)
    for k, start in [[14,17],[15,18],[16,19],[17,21],[18,23],[19,24],[20,25],[21,28],[22,30],[23,33],[24,37],[25,41],[26,60],[27,74],[28,73],[29,72],[30,71]]:
        for a in range(k+2, start):
            check(k, a, 1000, True)
        check(k, start, 1000)
        print(f'COVERED k={k} a>={k+2} margin 1/1000', flush=True)
    assert set(files) == {f.name for f in root.glob('*.json')}
    for name in sorted(files):
        print(files[name], name)
    print("All exact checks passed.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use standard Python without the -O switch')
    certify(Path(__file__).resolve().parent / "data")

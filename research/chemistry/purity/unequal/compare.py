"""Compare packed Lean arrays with the JSON certificates up to a common scale.

Run directly from the unequal/ directory. No Lean installation is needed for
this comparison. The theorem checks themselves run in Lean as in lean/README.md.
"""
import json
import re
from math import comb
from pathlib import Path


def read(poly):
    if poly == '[]':
        return []
    _, width, size, word = poly.split()
    assert word.isascii() and word.isdigit() and 1 <= len(word) <= 32768
    width, size = int(width), int(size)
    # Packed polynomial arrays can exceed Python's decimal-digit limit.
    chunks = [word[i:i+512] for i in range(0, len(word), 512)]
    word = 0
    for chunk in chunks:
        word = word*10**len(chunk) + int(chunk)
    assert 1 <= width <= 1024 and 1 <= size <= 100
    ans = []
    for _ in range(size):
        word, u = divmod(word, 1 << width)
        ans.append(u - (1 << (width-1)))
    assert word == 0
    return ans


def value(p, x):
    t = 0
    for z in reversed(p):
        t = t*x + z
    return t


def compare(root, code, k, a, fixed):
    stem = 'point' if fixed else 'from'
    filename = f'{stem}-{k}-{a}.json'
    data = json.loads((root / 'data' / filename).read_text())
    assert len(data) == 1 + k*(k-1)//2
    ns = ('Pt' if fixed else 'Ge') + str(k) + 's' + str(a)
    part = code.split('namespace FermionOffset.' + ns + '\n')[1]
    part = part.split('def d : Poly := ')[1].split('theorem line0')[0]
    packed = [read(p) for p in re.findall(r'unpack \d+ \d+ \d+|\[\]', part)]
    assert len(packed) == 1 + k*(k+1)//2
    raw, full = data[0][0], packed[0][0]
    assert min(raw, full) > 0
    h = max(max(map(len, data))-1+k, max(map(len, packed))-1)
    # Both sides of each equality have degree at most h, including the
    # zeroth row. Point files need agreement only at the specified size.
    if fixed:
        h = 0
    for x in range(h+1):
        mat = [[0]*(k+1) for _ in range(k+1)]
        D = value(data[0], x)
        assert D*full == value(packed[0], x)*raw
        j = 1
        for b in range(2, k+1):
            for c in range(1, b):
                mat[c][b] = value(data[j], x)
                mat[b][c] = -mat[c][b]
                j += 1
        for c in range(1, k+1):
            # L_0c = -L_c0 and V_cc(b) uses upper argument a+x.
            t = -D if c == k else 0
            for b in range(1, k+1):
                t += mat[c][b] * sum((-1)**j * comb(c, j) * comb(a+x, j)
                                      * comb(k-c, b-j) for j in range(min(c, b)+1))
            mat[0][c] = t
        j = 1
        for b in range(1, k+1):
            for c in range(b):
                assert mat[c][b]*full == value(packed[j], x)*raw, (filename, c, b, x)
                j += 1
    print('MATCH', filename, 'arrays', len(packed), 'samples', h+1)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    root = Path(__file__).resolve().parent
    for k, start in [[15,18],[16,19],[17,21],[18,23],[19,24],[20,25],[21,28],[22,30],[23,33],[24,37],[25,41],[26,60],[27,74],[28,73],[29,72],[30,71]]:
        file = 'Offset' if k in (15, 16) else ('Larger' if k<24 else 'Verified')+str(k)
        code = (root / 'lean' / (file+'.lean')).read_text()
        if k == 27:
            code = (root / 'lean' / 'Points27.lean').read_text() + '\n' + code
        if k == 28:
            code = (root / 'lean' / 'Points28.lean').read_text() + '\n' + code
        if k == 29:
            code = (root / 'lean' / 'Points29.lean').read_text() + '\n' + code
        if k == 30:
            code = (root / 'lean' / 'Points30.lean').read_text() + '\n' + code
        for a in range(k+2, start+1):
            compare(root, code, k, a, a < start)
    print('All Lean payloads agree.')


if __name__ == '__main__':
    main()

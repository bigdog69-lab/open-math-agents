"""Verify the signed middle-cut tables with Python integers.

This reads each triangle directly from the proof sources. It uses the
defining binomial sum, without the moment recurrence or digit test.
Run python3 -I direct.py from anywhere. Python 3.9 or later.
"""
import re
from math import comb
from pathlib import Path


def unpack(t, k):
    scale = int(re.search(r"def S : ℕ := (\d+)", t)[1])
    assert scale > 0
    rows = re.findall(r"if n=(\d+) then \((\d+),(\d+)\) else", t)
    assert len(rows) == k
    g = [[0]*(k+1) for _ in range(k+1)]
    g[0][0] = scale
    for x, (index, width, digits) in enumerate(rows):
        assert x == int(index) and 1 <= int(width) <= 512
        radix = 1 << int(width)
        word = 0
        for start in range(0, len(digits), 256):
            part = digits[start:start+256]
            word = word*10**len(part) + int(part)
        for b in range(x+1, k+1):
            word, rem = divmod(word, radix)
            g[x][b] = rem - radix//2
            g[b][x] = -g[x][b]
        assert word == 0
    return scale, g


def test(k, scale, g):
    counts = [0, 0]
    binom = [[comb(n, r) for r in range(n+1)] for n in range(2*k+1)]
    for x, row in enumerate(g):
        assert 2*((1 << (3*k))*sum(map(abs, row)) + scale) + 1 <= 1 << 512
        for i in range(k+1):
            if x == k and i % 2 != k % 2:
                continue
            # Sum first over the nonnegative exponent from (1+z)^(k-i).
            val = sum((-1)**j*binom[i][j]*binom[k-x+i][j]
                      * sum(row[j+t]*c for t, c in enumerate(binom[k-i]))
                      for j in range(i+1))
            val -= scale if x == i == k else 0
            assert val >= 0, (k, x, i, val)
            counts[int(val > 0)] += 1
    print(f'k={k}  rows={k+1}  tight={counts[0]}  positive={counts[1]}')
    return sum(counts)


def check():
    if not __debug__:
        raise RuntimeError('Run this check without -O or -OO')
    base = Path(__file__).resolve().parent
    total, rows = 0, 0
    for lo, hi in [(56, 62), (63, 67), (68, 72)]:
        text = (base / f'H{lo}to{hi}.lean').read_text(encoding='utf-8')
        for k in range(lo, hi+1):
            chunk = text.split(f'namespace Half{k}\n')[1].split(f'end Half{k}\n')[0]
            scale, g = unpack(chunk, k)
            total += test(k, scale, g)
            rows += len(g)
    assert rows == 1105
    print(f'Checked all {total} required inequalities in {rows} rows.')


if __name__ == '__main__':
    check()

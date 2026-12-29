"""Build the CIX family. Only the standard library is needed."""
import argparse
from itertools import combinations
from pathlib import Path


def edges(t):
    if t < 1:
        raise ValueError('Supply a positive number of blocks')
    missing = set()
    for s in range(t):
        for i in range(9):
            a = 18 * s + i
            b = a + 9
            missing.add((a, b))
            missing.add((a, 18 * s + 9 + (i + 1) % 9))
            missing.add(tuple(sorted((b, 18 * s + 9 + (i + 4) % 9))))
    if len(missing) != 27 * t:
        raise ArithmeticError('Inconsistent complement')
    for pair in combinations(range(18 * t + 2), 2):
        if pair not in missing:
            yield pair


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    p.add_argument('-t', type=int, default=1, help='number of blocks')
    args = p.parse_args()
    args.output.write_bytes(''.join(f'{i} {j}\n' for i,j in edges(args.t)).encode('ascii'))

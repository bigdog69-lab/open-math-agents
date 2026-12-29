"""Test the closed formula and give the inverse certificate for the supplied edge lists."""
from pathlib import Path
from itertools import combinations
import sys


def vector(i, t):
    return -1 if i < 18*t and i%18 < 9 else 1


def u(d):
    return (1,0,-1,-1,1,1,-1,-1,0)[d % 9]


def block_inverse(i, j):
    if i > j:
        return block_inverse(j,i)
    d = j-i
    if j < 9:
        return int(i==j) + 2*u(d) + u(d+1) + u(d-1)
    if i < 9:
        return -u(d)-u(d-1)
    return u(d)


def entry(i,j,t):
    v = vector(i,t)*vector(j,t)
    if max(i,j) >= 18*t:
        return v - int(i == j)
    if i//18 != j//18:
        return v
    return v - block_inverse(i%18,j%18)


def test(path):
    rows = [tuple(map(int,s.split())) for s in path.read_text().splitlines()]
    n = 1 + max(max(row) for row in rows)
    t,rem = divmod(n-2,18)
    if t < 1 or rem:
        raise ValueError('wrong order')
    if rows != [(i,j) for i,j in combinations(range(n),2) if entry(i,j,t)]:
        raise ValueError('edge list differs from inverse support')
    nb = [[] for i in range(n)]
    for i,j in rows:
        nb[i].append(j)
        nb[j].append(i)
    b = [[entry(i,j,t) for j in range(n)] for i in range(n)]
    for i in range(n):
        if b[i][i] != (-2 if vector(i,t) == -1 else 0):
            raise ValueError('wrong diagonal')
        for j in range(n):
            if sum(b[k][j] for k in nb[i]) != (i == j):
                raise ValueError('wrong product')
    print('inverse and support verified', n, 'vertices')
    return b


if __name__ == '__main__':
    if not sys.argv[1:]:
        raise SystemExit('Usage: python3 formula.py answer.txt [more files]')
    for file in sys.argv[1:]:
        test(Path(file))

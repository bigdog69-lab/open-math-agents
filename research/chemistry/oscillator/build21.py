"""A 14-cycle carrying a constant current and a reversible path of length 8."""
import json
from pathlib import Path


def rates():
    W = [[0]*21 for _ in range(21)]
    for i in range(14):
        a = [55, 28, 18, 14, 18, 28, 55][i%7]
        j = (i+1)%14
        W[i][j] = a+23
        W[j][i] = a
    path = [0, 14, 15, 16, 17, 18, 19, 20, 7]
    for i, j, a in zip(path, path[1:], [38, 99, 177, 218, 218, 177, 99, 38]):
        W[i][j] = W[j][i] = a
    return W


if __name__ == '__main__':
    out = Path(__file__).with_name('rates21.json')
    out.write_text('[\n'+',\n'.join(json.dumps(row) for row in rates())+'\n]\n')

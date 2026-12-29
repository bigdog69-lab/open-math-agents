"""Reconstruct the exact Lean statements from the integer certificate.

In each loop, cyclically start just after the unique upward crossing.
The two copies of each ray in answer.json are otherwise unchanged.
"""
from pathlib import Path
import json
import sys

root = Path(__file__).resolve().parent
data = json.loads((root/'answer.json').read_text())
assert data['denominator'] == 10**14


def section(i, band):
    c = ['p', 'q'][i]
    s = ['(-1)', '1'][i]
    assert band['center'] == [[1,1], [2,3]][i]
    assert band['time_direction'] == [-1, 1][i]
    y = band['center'][1]*data['denominator']
    assert len(band['inner']) == len(band['outer']) == [216,453][i]
    rows = list(zip(band['inner'], band['outer']))
    cross, = [t for t, r in enumerate(rows)
              if r[0][1] <= y < rows[(t+1) % len(rows)][0][1]]
    z = cross+1
    rows = rows[z:]+rows[:z]

    def form(r):
        (a,b), (x,y) = r
        return f'(({a}, {b}), ({x}, {y}))'

    return (f'def rays_{c} : List Row :=\n  ['+',\n   '.join(map(form,rows))+']\n\n'
            f'theorem check_{c} : cycle {c} {s} rays_{c} = true := by decide +kernel\n')


src = (root/'Enclosures.lean').read_text()
cert = '\n'.join(section(i,row) for i,row in enumerate(data['annuli']))
assert len(data['annuli']) == 2
if sys.argv[1:] == ['--print']:
    print(cert, end='')
else:
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    assert src.split('-- Begin polygon data\n')[1].split('-- End polygon data')[0] == cert
    print('Lean data agree exactly after cyclic rotation of both pairs.')

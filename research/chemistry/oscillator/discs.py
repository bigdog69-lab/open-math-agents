"""Regenerate proposed spectral discs using python-flint.

The verifier does not need python-flint or any assumptions about this step.
"""
from flint import fmpz_mat, ctx, arb
from pathlib import Path
import json
import sys

ctx.prec = 160


def propose(rows):
    n = len(rows)
    Q = [row[:] for row in rows]
    for i, row in enumerate(Q):
        row[i] = -sum(row)
    P = fmpz_mat(Q).charpoly()
    roots = sorted(P.complex_roots(), key=lambda t: (float(t[0].real), float(t[0].imag)), reverse=True)
    assert len(roots) == n and all(m == 1 for z,m in roots)
    print('leading roots', roots[:4])
    s = sum(arb(u-v)*(arb(u)/v).log() for i,row in enumerate(rows)
            for j,u in enumerate(row) if (v := rows[j][i]) < u)/n
    z = roots[1][0]
    print('entropy',s,'ratio',-z.real*s/z.imag**2)
    D = 10**12
    def nearest(x):
        return int((x*D+arb(1)/2).floor().unique_fmpz())
    return dict(scale=D, radius=4, centers=[[nearest(z.real),nearest(z.imag)] for z,m in roots])


if __name__ == '__main__':
    path = Path(sys.argv[1])
    out = Path(sys.argv[2])
    data = propose(json.loads(path.read_text()))
    out.write_text(json.dumps(data,indent=2)+'\n')

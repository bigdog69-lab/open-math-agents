"""Independently total the loops and check the arithmetic in the output table."""
from collections import Counter
from itertools import product
from discs import caps
from cylinder import frame
import sys
def total():
    groups=graphs=eq=0
    rows=[]
    for m in range(3,10):
        for p in range(1+m//2):
            q=m-p
            g,P,Q,t,r,s=frame(p,q)
            E=((m+3)//4+2)*t
            H=2+((m-1)*Q+t-1+t-1)//t
            Z=Counter(len(A)for A in caps(p,q))
            if not Z:
                rows.append(f'{p} {q} caps 0')
                continue
            cnt=sum(Z.values())
            local=win=0
            for a,b in product(Z,repeat=2):
                N=Z[a]*Z[b]*g
                for i in range(t):
                    lo=50 if m==5 else 218
                    n0=2*g*(2*E+i)+a+b
                    start=(lo-n0+2*m-1)//(2*m)
                    assert 2*E+i+t*start>=2*t+1
                    local+=N*(4+max(0,H-start))
                    if m==5 or (m==6 and ((p==3 and n0%6==2) or (p==2 and n0%12 in (0,4)) or (p==1 and n0%12 in (6,10)))):
                        win+=N
            x=cnt*cnt*m
            rows.append(f'{p} {q} caps {cnt} sizes {min(Z)} {max(Z)} H {H} sequences {x} equal {win} graphs {local}')
            groups+=x
            graphs+=local
            eq+=win
    return groups,graphs,eq,rows
if __name__=='__main__':
    groups,graphs,eq,rows=total()
    if len(sys.argv)==2:
        stored=open(sys.argv[1]).read().splitlines()
        assert len(stored)==len(rows)+1
        assert [x.split(' other minima')[0]for x in stored[:-1]]==rows
        assert stored[-1].startswith('PASS widths 3 to 9, sequences %d, graphs %d,'%(groups,graphs))
    else:print('\n'.join(rows))
    print('Sequences',groups,'evaluations',graphs,'winning width-five and six sequences',eq)

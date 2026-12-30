"""Check Yang certificates with 28 particles in even dimension d >= d_min.

Here h=(d-36)/2 is integral. The polynomial coordinates always start
at 36. An initial segment can be excluded from the interval proof.
The last line states exactly the dimension bound that was checked.
Smaller dimensions use the separate certificates in sector28.py.
"""
import gc, gzip, json, sys
from pathlib import Path
from fractions import Fraction as F
if __name__ == '__main__' and sys.argv[1:2] == ['--fast']:
    from quick28 import checked_blocks, Moment, compact, fixed, check_tree, raygram
    del sys.argv[1]
else:
    from quick import checked_blocks, Moment, compact, fixed, check_tree, raygram
from verify import raynull


def proof(A,D,level):
    # Choose the grid to make the Frobenius rounding error < 2^(-level)/8.
    nr=A[0].nrows()*A[0].ncols()
    exponent=max(32, ((nr*(8<<level)**2).bit_length()+1)//2)
    G,U,n=compact.compact_gram(A,D,level,1<<exponent)
    print('Grid exponent',exponent,flush=True)
    print("Compressed Gram. Checking",len(G),"controls at dimension",n,flush=True)
    Q=fixed(G,U,n)
    gc.collect()
    count=check_tree(Q,n,level)
    print("Gram lower bound passed on",count,"intervals, singular value >= 2^-"+str(level),flush=True)
    return count


def dimension_checks(A,D,cert):
    skip = cert.get('skip', 0)
    assert type(skip) is int and 0 <= skip <= 2
    level,bits=cert['level'],cert['bits']
    T=cert['T']
    assert type(T)is int and T>0
    sizes=cert['sz']
    end=F(0)
    for chart in cert['charts']:
        left,right=raynull.check_chart(A,D,level,bits,chart,sizes)
        assert left==end
        print("Exact residual and positive weights:",left,"to",right,flush=True)
        end=right
    m=len(A)-1
    for h,(r,Q) in enumerate(cert['isolated'], start=skip):
        # Evaluate the homogeneous polynomial exactly at T/(T+2h).
        H=A[-1]*T**m
        for i in range(m):
            H+=A[i]*(T**i*(2*h)**(m-i))
        den=D*(T+2*h)**m
        assert raynull.check_chart([H],den,level,bits,[0,1,r,[Q]],sizes)==(0,1)
        print("Exact residual and positive weights at dimension",cert['minimum']+2*h,flush=True)
    assert F(T,T+2*(skip+len(cert['isolated'])))<=end


def verify(path):
    cert=json.loads(gzip.decompress(path.read_bytes()))
    p,q=cert['p'],cert['q']
    d0,base=cert['minimum'],cert['sample']
    assert raygram.ints([p,q,d0,base]) and min(p,q)>=3 and p%2==q%2==1
    assert d0%2==base%2==0 and p+q<=d0<=base and 2*p+q<=base
    assert d0 == 36 and p+q == 28 and 7 <= min(p,q) <= 13
    assert path.name==f'{p}-{q}.json.gz'
    print("Checking",path.name,flush=True)
    a=Moment(p,q,d0)
    blocks=checked_blocks(a,cert)
    A,D,w=raygram.polynomial(blocks,cert)
    del blocks
    gc.collect()
    print("Map width",w,"plus 1. Degree",len(A)-1,flush=True)
    dimension_checks(A,D,cert)
    proof(A,D,cert['level'])
    print("PASS",p,q,"at every even dimension >=",d0+2*cert.get('skip', 0),flush=True)

if __name__=='__main__':
    if len(sys.argv)<2:raise SystemExit("provide one or more *.json.gz files")
    for file in sys.argv[1:]:
        verify(Path(file))
        gc.collect()

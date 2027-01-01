"""Check transcript coverage and totals. The full mode regenerates the rows."""
from pathlib import Path
from math import comb
from hashlib import sha256
from ast import literal_eval
import sys
def load(path):
    return [line.split()for line in Path(path).read_text().splitlines()]
def check_boxes(path):
    v=load(path)
    keys=iter((a,b)for a in range(3,11)for b in range(a,100//a+1))
    nl=nd=fail=0
    for a,b,t,q,r,h,*other in v:
        a,b,t,q,r=map(int,(a,b,t,q,r))
        assert (a,b)==next(keys)
        assert 2*a*b+1==t and q==a*b//2 and t*q==r
        assert len(bytes.fromhex(h))==32
        nl+=t;nd+=r
        if other!=['-']:
            n,k,u,z,w=literal_eval(" ".join(other))
            assert b<=n<=b+2*a*b and q<k<a*b
            assert z*z<u*w
            fail+=1
            if a==b==8:assert (n,k,u,z,w)==(13,61,47773,212,1)
    assert next(keys,None) is None
    assert (len(v),nl,nd)==(97,12165,437344)
    print("Flakes",len(v),"pairs",nl,"rows",nd,"positive differences")
    print("Pairs with a tail failure of log-concavity in the sample",fail)
def check_strips(path):
    v=load(path)
    assert len(v)==13
    totals=[0]*10
    for d,row in enumerate(v,1):
        t,c,r,s,n,m,e,l,q,f=map(int,row)
        assert d==t and c==comb(2*t,t)//(t+1)
        assert c<=r*4<=c*4 and s==(t+1)**2//4
        assert n>=s-1 and (4*(n+1)+5-3*s)**2 >= (s+1)**3
        assert n<s or (4*n+5-3*s)**2 < (s+1)**3
        assert m>r and e>=m-r and not f
        for j,x in enumerate(row):totals[j]+=int(x)
    print("Strips",totals[1],"words",totals[2],"orbits",totals[7],"length tests",totals[8],"comparisons")
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Keep assertions enabled.')
    check_boxes("flakes.log")
    if len(sys.argv)==1:check_strips("strips.log")

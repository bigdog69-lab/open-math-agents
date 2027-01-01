"""Verify binomial-basis certificates for all third lengths n >= b."""
from math import comb
from collections import defaultdict
from hashlib import sha256
import sys
def count(a,b,n):
    # MacMahon's boxed plane-partition formula
    num=den=1
    for i in range(1,a+1):
        num*=comb(b+i-1+n,b)
        den*=comb(b+i-1,b)
    assert num%den==0
    return num//den
def process(a,b,V):
    m=a*b
    q=m//2
    assert len(V)==2*m+1
    h=sha256()
    first_failure=None
    for i,r in enumerate(V):
        n=i+b
        assert len(r)==m+1 and all(c>=0 for c in r)
        assert r[0]==count(a,b,n)
        assert r[q]>0
        assert all(x>=y for x,y in zip(r[q:],r[q+1:]))
        for j in range(1,m):
            if r[j]**2<r[j-1]*r[j+1] and first_failure is None:
                first_failure=(n,j,r[j-1],r[j],r[j+1])
        h.update((' '.join(format(x,'x') for x in r)+'\n').encode())
        if n==a+b-3 and a>=3:
            d=m-2
            assert r[d+1:]==[0,0] and r[d]==1 and r[d-1]==(a+b)**2-3*(a+b)+4
            assert r[d-2]>=2*(comb(a+b,a)-a-b-2)+(d-1)*(r[d-1]-d)+comb(d,2)
    dcnt=0
    for j in range(1,q+1):
        values=[r[j]**2-r[j-1]*r[j+1] for r in V]
        while values:
            if values[0]<=0:
                raise ValueError((a,b,j,len(V)-len(values),values[0]))
            dcnt+=1
            values=[y-x for x,y in zip(values,values[1:])]
    print(a,b,len(V),q,dcnt,h.hexdigest(),first_failure or '-',flush=True)
def main():
    a,bmax=map(int,sys.argv[1:]);v=defaultdict(list)
    for line in sys.stdin:
        t=line.split()
        aa,b,n=map(int,t[:3])
        assert a==aa and a<=b<=bmax and n==b+len(v[b])
        v[b].append(list(int(x,16)for x in t[3:]))
    for b in range(a,bmax+1):process(a,b,v[b])
if __name__=='__main__':main()

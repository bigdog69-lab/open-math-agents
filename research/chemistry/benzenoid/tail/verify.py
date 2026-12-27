"""Exact-rational checks for the high-parameter flux comparison.
The small walk census is the output of walks.cpp. This program
also recomputes the number of returns by dynamic programming.
"""
from fractions import Fraction as Q
from collections import defaultdict
from pathlib import Path
import sys

def endpoint(k):
    # Fix initial edge of type 0 going from the first colour to the second.
    # Reverse propagation works because each oriented edge has two predecessors.
    steps=((0,0),(1,0),(0,1))
    ways={(0,0,0):1}
    for l in range(2,k+1):
        nxt=defaultdict(int)
        sign=1 if l%2==0 else -1
        for (x,y,prior),count in ways.items():
            for i,(a,b) in enumerate(steps):
                if i!=prior:
                    nxt[x+sign*a,y+sign*b,i]+=count
        ways=nxt
        assert sum(ways.values())==2**(l-1)
        if l%4==0:
            yield l,6*(ways.get((0,0,1),0)+ways.get((0,0,2),0)),max(ways.values())

def pscale(s):
    return (16+12*s**2)/(16+20*s**2+4*s**4)

def main():
    walks=Path(__file__).with_name('walks.txt')
    data=[list(map(int,r.split())) for r in walks.read_text().splitlines()]
    assert [r[0] for r in data]==list(range(8,33,4))
    dp={k:(n,m) for k,n,m in endpoint(36)}
    assert dp[4][0]==0
    for k,n,v,w in data:
        assert dp[k][0]==n and w*w*n>=v and 36*w<=k*k
    assert data[0][1:]==[0,0,0]
    assert [r[2] for r in data]==[0,768,21120,446400,9060096,177866304,3386045184]
    n,m=dp[36]
    assert n==969299556 and m==90603522
    c=Q(13,32)
    assert c*c+2*c+c/18>1 and 2*c-4*c*c-5*c/18>0
    assert 5*(Q(25,24)**4) < 6
    assert Q(25,24)**5 <= Q(5,4)
    print('36 return count',n,'maximum endpoint count',m)
    early=sum(Q(v,k)*c**k for k,_,v,_ in data)
    term36=Q(n,36)*36**2*c**36
    tailRatio=(2*c)**4*Q(44,40)**3
    assert tailRatio<1
    tail=Q(12*m*16*40**3,36**2)*c**40/(1-tailRatio)
    loss=early+term36+tail
    budget=Q(7,2000)
    assert loss<budget and 2*Q(7,10)**6-64*budget>Q(1,100)
    print('upper bounds in units of 1e-9')
    for label,x in (('through 32',early),('36',term36),('40 and higher',tail),('total',loss)):
        print(label,-((-x*10**9)//1))
    n=32
    low=sum(pscale(Q(i,n))**6*Q(i**5-(i-1)**5,80*n**5) for i in range(1,n+1))
    assert low>Q(259,100000)
    print('integrated leading term, lower bound in units of 1e-9',int(low*10**9))
    gap=low-Q(2,7)*budget
    assert gap>Q(159,100000) and gap*Q(7,11)>Q(1,1000)
    print('integral strictly above 159/100000 per unit of face loss')
    print('normalised tail strictly above 1/1000 per unit of face loss')

if __name__=='__main__':
    if not __debug__:sys.exit('Please enable assertions')
    main()

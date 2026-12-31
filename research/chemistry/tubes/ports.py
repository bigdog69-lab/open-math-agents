"""Prepare complete capped-tube inputs for collision.cpp on standard output."""
from collections import defaultdict
from itertools import combinations
import sys
from cylinder import frame, rim, degrees
from discs import discs, order, number, advance
from probe import dimensions


def port_rows(p,q):
    g,P,Q,t,r,s=frame(p,q)
    for i,j in rim(p,q):
        if i+P<t:
            yield 2*(i*g+j)
        else:
            yield 2*((i-Q)*g+(j+r)%g)+1


def disc_data(m,F):
    sides=defaultdict(list)
    for i,f in enumerate(F):
        for e in combinations(sorted(f),2):
            sides[e].append(i)
    ends=[]
    for i in range(m):
        x,=sides.pop(tuple(sorted((i,(i+1)%m))))
        ends.append(x)
    internal=[]
    for i,j in sides.values():
        internal.extend((i,j))
    assert len(internal)+m==3*len(F)
    return [len(F),*ends,*internal]


def main(p,q):
    g,P,Q,t,r,s=frame(p,q)
    E,K,C,D=dimensions(p,q)
    m=p+q
    assert 0<p<=q
    R=tuple(degrees(p,q))
    a=next(j for j,x in enumerate(rim(p,q))if x[0]==t-1)
    n=number(advance(R[a:]+R[:a],0))
    print(p,q,g,t,r,s,E,K,C,D,n)
    print(*port_rows(p,q))
    cnt=0
    for F in discs(p,q):
        print(*disc_data(m,F))
        cnt+=1
    assert n==cnt
    print(-1)


if __name__=='__main__':
    main(*map(int,sys.argv[1:]))

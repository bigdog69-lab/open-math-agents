"""A second construction and distance check for the Wiener index table.

Generate discs from the interior by inside.catalog. Work directly in the
cubic graph. Use integer bit sets to grow all distance balls at once.
"""
from collections import defaultdict, Counter
import sys
from itertools import product, combinations
from math import gcd
from inside import catalog, level_degrees, fits


def select(p,q):
    m=p+q
    deg,levels=level_degrees(p,q)
    mark=levels.index(max(levels))
    for F in sorted(catalog(m)):
        if fits(F,deg) and deg[mark]+sum(mark in f for f in F)==6:
            edges=defaultdict(list)
            for i,f in enumerate(F):
                for pair in combinations(sorted(f),2):
                    edges[pair].append(i)
            ports=[]
            for i in range(m):
                k,=edges.pop(tuple(sorted((i,(i+1)%m))))
                ports.append(k)
            links=list(edges.values())
            assert all(len(v)==2 for v in links)
            yield len(F),ports,links


def setup(p,q):
    g=gcd(p,q)
    P,Q=p//g,q//g
    t=P+Q
    # Coordinates for two unit moves. Choose transverse shifts
    # s and -r from a Bezout relation by direct search.
    r=next(a for a in range(Q) if (1-a*P)%Q==0)
    s=(1-r*P)//Q
    assert P*r+Q*s==1
    ports=[]
    i=j=0
    for _ in range(p+q):
        if i<Q:
            ports.append((i,j,0))
            i,j=i+P,(j+s)%g
        else:
            i,j=i-Q,(j+r)%g
            ports.append((i,j,1))
    assert i==j==0
    return g,P,Q,t,r,s,ports


def check(meta,L,rotation,A,B):
    g,P,Q,t,r,s,ports=meta
    a,ap,ah=A
    d,bp,bh=B
    high=2*g*L
    n=high+a+d
    graph=[[] for _ in range(n)]
    def edge(x,y):
        assert 0<=x<n and 0<=y<n and x!=y
        graph[x].append(y)
        graph[y].append(x)
    def tag(i,j,c):
        return 2*(i*g+j%g)+c
    for i in range(L):
        for j in range(g):
            v=tag(i,j,0)
            edge(v,v+1)
            if i+P<L:
                edge(v,tag(i+P,j+s,1))
            if i>=Q:
                edge(v,tag(i-Q,j+r,1))
    for idx,(i,j,c) in enumerate(ports):
        edge(tag(i,j,c),high+ap[idx])
        edge(tag(L-1-i,rotation-j-s+r,1-c),high+a+bp[idx])
    for x,y in ah:
        edge(high+x,high+y)
    for x,y in bh:
        edge(high+a+x,high+a+y)
    assert all(len(z)==len(set(z))==3 for z in graph)
    ball=[1<<v for v in range(n)]
    twice=0
    for _ in range(n):
        remaining=n*n-sum(map(int.bit_count,ball))
        if not remaining:break
        twice+=remaining
        ball=[old|ball[x]|ball[y]|ball[z] for old,(x,y,z) in zip(ball,graph)]
    else:raise AssertionError('disconnected')
    assert twice%2==0
    D=n**3+1175*n-20100-15*twice
    assert D>=0 and (D==0)==(g*t==5)
    return D,n,twice//2


def compare(p,q):
    m=p+q
    caps=list(select(p,q))
    meta=setup(p,q)
    g,P,Q,t,r,s,_=meta
    E=((m+3)//4+2)*t
    K=(m-1)*Q+t
    H=next(h for h in range(2,20) if (h-2)*t+1>=K)
    low=min([x[0] for x in caps],default=0)
    high=max([x[0] for x in caps],default=0)
    minima=[10**14]*3
    counts=Counter()
    cases=total=0
    for A,B,rho,offset in product(caps,caps,range(t),range(g)):
        cases+=1
        bound=50 if m==5 else 170
        start=next(j for j in range(-5,50)
                   if 2*g*(2*E+rho+j*t)+A[0]+B[0]>=bound)
        anchor=max(start,H)
        row=[]
        for j in range(start,anchor+6):
            L=2*E+rho+j*t
            value,n,W=check(meta,L,offset+j*(s-r),A,B)
            counts[n,W]+=1
            total+=1
            if j>=anchor:
                row.append(value)
        for k in range(3):
            assert row[0]>=0
            minima[k]=min(minima[k],row[0])
            row=[b-a for a,b in zip(row,row[1:])]
        assert row==[48*m*m*(m-5)]*3
    if detail:
        for (n,W),count in sorted(counts.items()):
            print(p,q,n,W,count,file=detail)
    assert cases==m*len(caps)**2
    extra=(', minima '+' '.join(map(str,minima))) if cases else ''
    print(f'p q {p} {q}, caps {len(caps)}, sizes {low} {high}, threshold {H}, groups {cases}, graphs {total}{extra}',flush=True)
    return cases,total


if __name__=='__main__':
    assert __debug__
    assert len(sys.argv) in (1,2)
    detail=open(sys.argv[1],'w') if len(sys.argv)==2 else None
    data=[compare(p,m-p) for m in range(3,8) for p in range(m//2+1)]
    if detail:detail.close()
    print(f'PASS {len(data)} rim types, {sum(x for x,y in data)} sequences, {sum(y for x,y in data)} graph evaluations.')

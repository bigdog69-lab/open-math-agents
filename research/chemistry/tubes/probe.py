"""Reproduce the examples and test the central identities in Tubes.pdf.

The experiments are checks on explicit graphs. The length argument is in the note.
"""
from cylinder import audit, complete, distances, axial, frame, fillings
from itertools import islice, combinations
from math import gcd
from functools import cache
from collections import Counter


def dimensions(p,q):
    g,P,Q,t,_,_=frame(p,q)
    m=p+q
    E=((m+3)//4+2)*t
    K=(max(p,q)**2+g-1)//g+t
    return E,K,K+t+E,K+3*t+E


def layers(p,q,L,a,n):
    g,P,Q,t,_,_=frame(p,q)
    m=p+q
    h=gcd(2*g,m)
    assert n%2==0
    r=(2*a-n+2*g*(P+1)-m)%(2*h)
    s=1 if r<=h else -1
    b=min(r,2*h-r)
    assert (h-b)%2==0
    return h,b,s


def anchors(p,q,L,a,n,slope,sign):
    g,P,Q,t,_,_=frame(p,q)
    m=p+q
    for c,V in enumerate([P,Q]):
        i,rem=divmod(sign*slope+m+n-2*a-2*g*(V+1),4*g)
        if rem==0:
            assert 0<=i<L
            for j in range(g):
                yield i,j,c,sign


def groups(p,q,L,a,n):
    m=p+q
    h,b,s=layers(p,q,L,a,n)
    def get(z,orient):
        rows=list(anchors(p,q,L,a,n,z,orient))
        assert len(rows)==h
        return rows
    X=get(b,s)
    if b==0:
        return 'zero',b,X,b,[]
    if b==m:
        return 'axis',b,X,b,[]
    if b==h:
        return 'half',b,X+get(b,-s),3*b,get(3*b,s)
    if h>2*b:
        return 'thin',b,X,b,[]
    if h%(h-b)==0:
        return 'divisor',b,X,2*h-b,get(2*h-b,-s)
    return 'other',b,X,2*h-b,get(2*h-b,-s)


def example(p,q,L,A,B,twist=0,detail=False):
    g,P,Q,t,r,s=frame(p,q)
    m=p+q
    E,K,C,D=dimensions(p,q)
    a=len(A)
    G=audit(complete(p,q,L,A,B,twist))
    n=len(G)
    h,b,sign=layers(p,q,L,a,n)
    V,step=axial(p,q,L,a)
    mode,b,X,w,Y=groups(p,q,L,a,n)
    @cache
    def T(x):
        return sum(distances(G,x))
    def point(R,j):
        u,k,c,eps=R
        x=V(u,k,c)
        for _ in range(abs(j)):
            x=step(x,eps if j>0 else -eps)
        return x
    def clear(R):
        return min(R[0],L-1-R[0])
    def origin(R):
        return T(point(R,0))
    def pick():
        if mode=='zero':
            yield X[0],1,X[0],-1
        if mode=='axis':
            yield X[0],0,X[0],-1
        for Z,u in ((X,b),(Y,w)):
            if not u:
                continue
            for R,S in combinations(Z,2):
                j,rem=divmod(origin(S)-origin(R),2*u)
                if rem==0:
                    yield R,j,S,-j
        if w>b:
            for R in X:
                for S in Y:
                    j,rem=divmod(origin(R)-origin(S),w-b)
                    if rem==0:
                        yield R,j,S,j
    assert min(map(clear,X+Y))>=D
    for Z,u in ((X,b),(Y,w)):
        for R in Z:
            for j in range(-2,3):
                assert T(point(R,j))==m*j*j+u*j+origin(R)
    if detail:
        print('phase',h,b,mode,'K E C D',K,E,C,D)
        for z,Z in ((b,X),(w,Y)):
            for R in Z:
                print('anchor',z,R,point(R,0),origin(R),origin(R)%4)
    choices=list(pick())
    if not choices:
        assert mode=='other'
        return
    R,j,S,k=min(choices,key=lambda t:abs(t[1]))
    assert abs(k)<=abs(j)+1
    # Keep both selected finite subpaths clear of either end.
    pad=max(0,(C+t*max(abs(j),abs(k))-min(clear(R),clear(S))+t-1)//t)
    # Shift both caps by the same number of periods. After reindexing,
    # the right attachment twist advances by twice the transverse shift.
    for d in sorted(set([0,pad,pad+1])):
        F=G if d==0 else audit(complete(p,q,L+2*d*t,A,B,(twist+2*d*(s-r))%g))
        # Coordinates of the anchored vertices in the new indexing. The left
        # cap retains its numbering. Reanchoring the centre adds (t,s-r).
        V1,step1=axial(p,q,L+2*d*t,a)
        @cache
        def T1(x):
            return sum(distances(F,x))
        def at(row,j0=0):
            i,l,c,eps=row
            u=V1(i+d*t,l+d*(s-r),c)
            for _ in range(abs(j0)):
                u=step1(u,eps if j0>0 else -eps)
            return u
        if d:
            delta={T1(at(U))-origin(U)for U in X+Y}
            assert len(delta)==1,delta
        if d>=pad:
            x,y=at(R,j),at(S,k)
            assert x!=y and T1(x)==T1(y)
            if detail:
                print('collision',d,j,k,x,y,T1(x),len(F))
    return mode,b,R,j,S,k,pad,n


def check_steps(p,q,L,A,B,twist):
    g,P,Q,t,_,_=frame(p,q)
    m=p+q
    a=len(A)
    G=audit(complete(p,q,L,A,B,twist))
    T=[sum(distances(G,i)) for i in range(len(G))]
    V,step=axial(p,q,L,a)
    _,_,C,_=dimensions(p,q)
    count=0
    for i in range(C,L-C):
        for c,U in enumerate([P,Q]):
            if i+U>=L-C:
                continue
            for j in range(g):
                x=V(i,j,c)
                y=step(x)
                assert y in G[x]
                assert T[y]-T[x]==4*g*i+2*a-len(G)+2*g*(U+1)
                count+=1
    return count,len(G),len(set(T))

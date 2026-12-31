"""Fill triangulated discs with a prescribed boundary degree pattern."""
from functools import cache
from collections import Counter
from itertools import combinations
from cylinder import frame, rim, degrees

# A positive entry 3..6 is the degree already accounted for, including
# both sides of the rim. A nonpositive entry -e prescribes exactly e
# additional neighbours on the still unfilled side of the polygon.
def add_edge(i):
    if i==0:
        return 7
    return i+1


def choices(i):
    if i<=0:
        return range(-i,-i+1)
    return range(max(0,5-i),7-i)


def highest(i):
    return 6-i if i>0 else -i


def charge(B):
    return 6+sum(highest(i)-2 for i in B)


def select(B):
    U=list(map(highest,B))
    if min(U)!=1:
        return U.index(min(U))
    for i,h in enumerate(U):
        if h==1:
            for j in range(1,len(B)):
                v=U[(i+j)%len(B)]
                if v!=2:
                    if v==1:
                        return i
                    break
    return U.index(1)


def order(B):
    a=min(range(len(B)),key=lambda i:B[i:]+B[:i])
    W=B[a:]+B[:a]
    i=(a+select(W))%len(B)
    return i,B[i:]+B[:i]


def splits(B):
    assert 1 in choices(B[0])
    n=len(B)
    for i in range(2,n-1):
        for t in choices(B[i]):
            for a in range(t):
                b=t-1-a
                U=(0,)+B[1:i]+(-a,)
                V=(-b,)+B[i+1:]+(0,)
                assert charge(U)+charge(V)<=charge(B)
                yield i,U,V


def advance(B,k):
    assert len(B)>3 or k==1
    return (3,)*k+(add_edge(B[1]),)+B[2:-1]+(add_edge(B[-1]),)


def number(B):
    if max(B)>6 or charge(B)<0:
        return 0
    return tally(order(B)[1])


def split_count(B):
    return sum(number(U)*number(V) for _,U,V in splits(B))


active=set()
@cache
def tally(B):
    assert B not in active
    active.add(B)
    assert highest(B[0])<=1
    n=len(B)
    z=0
    if 1 in choices(B[0]):
        z+=split_count(B)
    if n==3 and all(0 in choices(v) for v in B):
        z+=1
    for k in choices(B[0]):
        if n>3 or k:
            z+=number(advance(B,k))
    active.remove(B)
    return z


def fill(B,R,w):
    """Yield (triangles, next free index), using labelled boundary vertices."""
    if number(B)==0:
        return
    j,B=order(B)
    R=R[j:]+R[:j]
    v,x,y=R[0],R[-1],R[1]
    n=len(B)
    if 1 in choices(B[0]):
        for i,U,V in splits(B):
            if number(U)*number(V):
                for F,z in fill(U,R[:i+1],w):
                    for G,r in fill(V,R[i:]+R[:1],z):
                        yield F+G,r
    if n==3 and all(0 in choices(t) for t in B):
        yield [(x,v,y)],w
    for k in choices(B[0]):
        if n==3 and k==0:
            continue
        child=advance(B,k)
        if not number(child):
            continue
        F=[(x,v,w),(v,w,y)] if k else [(x,v,y)]
        for G,r in fill(child,([w]if k else [])+R[1:],w+k):
            yield F+G,r


def audit_cap(p,q,F,z):
    m=p+q
    assert len(F)==2*z-m-2
    assert len(set(tuple(sorted(f)) for f in F))==len(F)
    edges=Counter()
    deg=degrees(p,q)+[0]*(z-m)
    links=[{} for _ in range(z)]
    for f in F:
        assert len(set(f))==3
        for u,v in combinations(sorted(f),2):
            edges[u,v]+=1
            w=next(k for k in f if k not in (u,v))
            links[w].setdefault(u,set()).add(v)
            links[w].setdefault(v,set()).add(u)
    ring={tuple(sorted((i,(i+1)%m)))for i in range(m)}
    assert {k for k,v in edges.items()if v==1}==ring
    assert set(edges.values())=={1,2}
    for i,j in set(edges)-ring:
        deg[i]+=1
        deg[j]+=1
    assert deg.count(5)==6 and deg.count(6)==z-6
    for j,G in enumerate(links):
        assert all(len(u)in [1,2] for u in G.values())
        assert sum(len(u)==1 for u in G.values())==2*int(j<m)
        path=[next(iter(G))]
        for i in path:
            for h in G[i]:
                if h not in path:
                    path.append(h)
        assert len(path)==len(G)


def discs(p,q,test=True):
    """Remove full layers until a site at the highest rim level is pentagonal."""
    g,P,Q,t,_,_=frame(p,q)
    m=p+q
    assert P>0 and Q>0
    B=tuple(degrees(p,q))
    R=list(range(m))
    sites=[j for j,(i,_)in enumerate(rim(p,q)) if i==t-1]
    assert len(sites)==g
    for a in sites:
        C=B[a:]+B[:a]
        assert C[0]==5 and split_count(C)==0
        W=advance(C,1)
        B=W[-a:]+W[:-a]
    assert B==tuple(3+((i+1)%t>=P)+((i+1)%t>=Q)for i,_ in rim(p,q))
    B=tuple(degrees(p,q))
    a=sites[0]
    B=B[a:]+B[:a]
    R=R[a:]+R[:a]
    ear=(R[-1],R[0],R[1])
    if m==3:
        assert not all(0 in choices(d) for d in B)
        return
    C=advance(B,0)
    count=0
    for F,z in fill(C,R[1:],m):
        W=[ear]+F
        if test:
            audit_cap(p,q,W,z)
        yield W
        count+=1
    assert count==number(C) and not active


def caps(p,q):
    """All normalized marked caps at the standard rim."""
    if p:
        yield from discs(p,q)
    else:
        # At least one site has one new neighbor. Rotate so it comes first.
        B=(-1,)+(4,)*(q-1)
        cnt=0
        for F,z in fill(B,list(range(q)),q):
            audit_cap(p,q,F,z)
            yield F
            cnt+=1
        assert cnt==number(B) and not active

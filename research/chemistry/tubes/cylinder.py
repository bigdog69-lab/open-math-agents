"""Capped honeycomb cylinders in axial coordinates. Python 3.10+, no dependencies."""
from collections import Counter,defaultdict
from itertools import combinations
from math import gcd


def frame(p,q):
    g=gcd(p,q)
    P,Q=p//g,q//g
    t=P+Q
    # P*r+Q*s=1. A lattice site (x,y) has coordinates (P*x+Q*y,s*x-r*y).
    assert p>=0 and q>=1 and p+q>=5
    if Q==1:
        r,s=0,1
    else:
        r=pow(P,-1,Q)
        s=(1-P*r)//Q
    assert P*r+Q*s==1
    return g,P,Q,t,r,s


def rim(p,q):
    g,P,Q,t,r,s=frame(p,q)
    b=[]
    i=j=0
    for _ in range(p+q):
        b.append((i,j))
        if i+P<t:
            i,j=i+P,(j+s)%g
        else:
            i,j=i-Q,(j+r)%g
    assert (i,j)==(0,0) and len(set(b))==p+q
    return b


def degrees(p,q):
    _,P,Q,_,_,_=frame(p,q)
    return [3+(i>=P)+(i>=Q) for i,j in rim(p,q)]


def fillings(p,q,limit,restrict=True):
    """Grow triangulated discs by completing one boundary fan at a time.
    The limit and the optional first fan constraint only select examples.
    """
    D=degrees(p,q)
    m=p+q
    start=list(enumerate(D))
    def rec(R,k,F,f):
        if k>m+limit or f>6:
            return
        a=max(range(len(R)),key=lambda i:R[i][1])
        R=R[a:]+R[:a]
        v,d=R[0]
        if d>6:
            return
        if len(R)==3:
            if all(5<=h<=6 for _,h in R):
                assert f+sum(h==5 for _,h in R)==6
                yield F+[(v,R[1][0],R[2][0])]
            return
        u,i=R[-1]
        w,j=R[1]
        for z in range(max(0,5-d),7-d):
            if restrict and not F and d==5 and z!=0:
                continue
            line=[u]+list(range(k,k+z))+[w]
            new=[(o,3)for o in line[1:-1]]+[(w,j+1)]+R[2:-1]+[(u,i+1)]
            triangles=[(v,a,b)for a,b in zip(line,line[1:])]
            yield from rec(new,k+z,F+triangles,f+int(d+z==5))
    yield from rec(start,m,[],0)


def complete(p,q,L,left,right,twist=0):
    """The vertices of the fullerene are triangles in the dual sphere."""
    g,P,Q,t,r,s=frame(p,q)
    assert L>=2*t+1
    m=p+q
    R=rim(p,q)
    def tag(i,j):
        return i*g+j%g
    def low(k):
        return tag(*R[k]) if k<m else (L+t)*g+2*(k-m)
    def high(k):
        if k>=m:
            return (L+t)*g+2*(k-m)+1
        i,j=R[k]
        return tag(L+t-1-i,twist-j)
    faces=[tuple(map(low,v))for v in left]
    for i in range(L):
        for j in range(g):
            a=tag(i,j)
            b=tag(i+t,j+s-r)
            faces.extend([(a,tag(i+P,j+s),b),(a,tag(i+Q,j-r),b)])
    faces.extend(tuple(map(high,v))for v in right)
    return faces


def audit(tris):
    """Verify a triangulated sphere by edge incidences, links and Euler's formula."""
    n=len(tris)
    edges=defaultdict(list)
    links=defaultdict(lambda:defaultdict(set))
    used=set()
    for i,f in enumerate(tris):
        a=tuple(sorted(f))
        assert len(set(a))==3 and a not in used
        used.add(a)
        for x,y in combinations(a,2):
            edges[x,y].append(i)
            z=next(t for t in a if t not in (x,y))
            links[z][x].add(y)
            links[z][y].add(x)
    assert len(links)-len(edges)+n==2
    assert Counter(map(len,links.values()))=={5:12,6:n//2-10}
    for link in links.values():
        assert all(len(v)==2 for v in link.values())
        todo=[next(iter(link))]
        for x in todo:
            for y in link[x]:
                if y not in todo:
                    todo.append(y)
        assert len(todo)==len(link)
    G=[[]for _ in tris]
    for i,j in edges.values():
        G[i].append(j)
        G[j].append(i)
    assert all(len(z)==len(set(z))==3 for z in G)
    distances(G,0)
    return G


def distances(G,x):
    d=[-1]*len(G)
    d[x]=0
    path=[x]
    for i in path:
        for j in G[i]:
            if d[j]<0:
                d[j]=d[i]+1
                path.append(j)
    assert len(path)==len(G)
    return d


def axial(p,q,L,a):
    g,P,Q,t,r,s=frame(p,q)
    def vertex(i,j,c):
        return a+2*(g*i+j%g)+c
    def step(v,d=1):
        i,j=divmod((v-a)//2,g)
        c=(v-a)%2
        if d==1:
            return vertex(i+P,j+s,1) if c==0 else vertex(i+Q,j-r,0)
        assert d==-1
        return vertex(i-Q,j+r,1) if c==0 else vertex(i-P,j-s,0)
    return vertex,step

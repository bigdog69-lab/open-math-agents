"""Reconstruct the two tables in verify.py from triangular-lattice paths.

Pure Python. Vertices are unordered triples of pairwise adjacent cells.
All tests are exact, including the separate determinant sanity checks.
"""
from collections import Counter
from itertools import combinations, product
from verify import data, expand

D = ((1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1))

def add(u,v):
    return u[0]+v[0],u[1]+v[1]

def triangle(a,b,t):
    return frozenset([(a+1,b),(a,b+1),(a+1-t,b+1-t)])

def ends(u):
    for j,s in enumerate(D):
        yield frozenset([u,add(u,s),add(u,D[(j+1)%6])])

def neighbors(t):
    a={v for u in t for v in ends(u) if len(t&v)==2}
    assert len(a)==3
    return a

def paths(P):
    if len(P)==5:
        yield P
    else:
        for z in neighbors(P[-1]):
            if z!=P[-2]:
                yield from paths(P+[z])

def spin(t,r,s):
    def move(x,y):
        if s:
            x,y=y,x
        for _ in range(r):
            x,y=-y,x+y
        return x,y
    return frozenset(move(x,y) for x,y in t)

def signature(P):
    variants=[]
    for r,s in product(range(6),range(2)):
        T=[spin(t,r,s) for t in P]
        a,b=min(set.union(*map(set,T)))
        U=tuple(tuple(sorted((x-a,y-b) for x,y in u)) for u in T)
        variants.extend([U,U[::-1]])
    return min(variants)

def label(t):
    x=min(z[0] for z in t)
    y=min(z[1] for z in t)
    s=int((x,y) in t)
    assert t==triangle(x,y,s)
    return x,y,s

def classify():
    # Anchoring the first vertex leaves 2*3*2^3 oriented paths.
    counts=Counter()
    for s in (0,1):
        u=triangle(0,0,s)
        for v in neighbors(u):
            for P in paths([u,v]):
                assert len(set(P))==5
                roots=set().union(*P)
                assert len(roots)==7
                extra={p for t in P for p in neighbors(t)
                       if p<=roots and p not in P}
                assert len(extra)<=1
                counts[signature(P),bool(extra)]+=1
    assert sum(counts.values())==48 and len(counts)==3
    assert len([1 for _,bad in counts if bad])==1
    print("Oriented paths",sum(counts.values()),"orbits",len(counts))
    print("Forced sixth vertex",sum(c for (_,bad),c in counts.items() if bad))
    return {sig:n for (sig,bad),n in counts.items() if not bad}

def verify_shape(k):
    C=[triangle(0,0,0),triangle(0,1,1),triangle(0,1,0)]
    C+=[triangle(0,2,1),triangle(0,2,0)] if k==1 else [triangle(1,1,1),triangle(1,1,0)]
    R=sorted(set().union(*C))
    assert len(R)==7
    U=set(p for r in R for p in ends(r))
    assert {t for t in U if t<=set(R)}==set(C)
    P=sorted(set().union(*map(neighbors,C))-set(C),key=label)
    assert len(P)==7
    assert all(len(set(neighbors(p))&set(C))==1 for p in P)
    T=C+P
    fixed,diag,special,groups=data(k)
    edges=[(i,j) for i,j in combinations(range(12),2)
           if len(T[i]&T[j])==2]
    assert [e for e in edges if e[0]<5]==fixed
    assert [(i,j) for i,j,b,_ in special if not b]==[e for e in edges if e[0]>=5]
    assert [(i,j) for i,j in fixed if j<5]==[(i,i+1) for i in range(4)]
    assert len(special)==7
    assert len({(i,j) for i,j,_,_ in special})==7
    assert len({z for g in groups for z in g if z})==sum(bool(z) for g in groups for z in g)
    corners=[set(ends(r)) for r in R]
    assert all(len(K)==6 for K in corners)
    inner=[K-set(T) for K in corners]
    assert len(U)==12+sum(map(len,inner))
    assert all(not A&B for A,B in combinations(inner,2))
    # The two diagonals and signed off-diagonal of each sector.
    need=[[] for _ in P]
    vs=iter(groups)
    singles=[]
    for r,((i,j,b,im),G) in enumerate(zip(special,inner)):
        assert [T.index(x) for x in P if R[r] in x]==[i,j]
        L=len(G)
        assert L<=3 and im==int(L%2==0)
        sequence=G|{T[i],T[j]}
        assert all(len(set(neighbors(u))&sequence)==(2 if u in G else 1)
                   for u in sequence)
        if L==0:
            assert b==0
        elif L==1:
            assert b>0
            need[i-5].append(b)
            need[j-5].append(b)
            singles.append(b)
        else:
            a,d,c,e=next(vs)
            assert c==-b and bool(e)==(L==3)
            need[i-5].append(a)
            need[j-5].append(d)
    assert next(vs,None) is None
    assert len(singles)==len(set(singles))
    assert set(singles).isdisjoint(v for g in groups for v in g)
    assert list(map(tuple,need))==diag
    assert set(v for g in groups for v in g if v)|set(singles)==set(range(1,1+max(g[-1] for g in groups)))
    # Every dual adjacency among the roots is in the five triangles.
    links={tuple(sorted((a,b))) for a,b in combinations(R,2)
           if (a[0]-b[0],a[1]-b[1]) in D}
    assert links=={tuple(sorted(e)) for t in C for e in combinations(t,2)}
    assert len(links)==11
    print("Table",k,"center path",[label(t) for t in C])
    print("Roots",R)
    print("Ports",[label(t) for t in P])
    print("Intervening vertices",list(map(len,inner)),"internal root edges",len(links))
    return signature(C)

def mod_test(k):
    # Extra tests of the coefficient expansion by direct elimination in
    # F_65537 with i = 256, treating opposite phases as reciprocals.
    # No modular assumption enters the integer proof.
    p=65537
    I=256
    assert pow(I,2,p)==p-1
    fixed,diag,special,groups=data(k)
    terms=expand(k)
    def det(A):
        value=1
        for i in range(12):
            if not A[i][i]:
                h=next((j for j in range(i+1,12) if A[j][i]),None)
                if h is None:
                    return 0
                A[i],A[h]=A[h],A[i]
                value=-value
            t=A[i][i]
            value=value*t%p
            for j in range(i+1,12):
                s=A[j][i]*pow(t,-1,p)%p
                for l in range(i,12):
                    A[j][l]=(A[j][l]-s*A[i][l])%p
        return value
    for test in range(1,9):
        t=test**3+4
        v=[(z+test+1)**3+test for z in range(20)]
        h=[(2*z+test+3)**2+1 for z in range(7)]
        def plain(h):
            A=[[int(i==j) for j in range(12)] for i in range(12)]
            for i,j in fixed:
                A[i][j]=A[j][i]=I*t%p
            for i,V in enumerate(diag,5):
                A[i][i]=(1+t*t*sum(v[j] for j in V))%p
            for a,(i,j,b,im) in zip(h,special):
                w=t*t*v[abs(b)] if b else t
                if b<0:
                    w=-w
                if im:
                    w*=I
                A[i][j]=w*a%p
                A[j][i]=w*pow(a,-1,p)%p
            return det(A)
        gap=0
        for (d,m,w),c in terms.items():
            a=c*pow(t,d,p)
            for z in m:
                a=a*v[z]%p
            r=1
            for x,y in zip(h,w):
                r=r*pow(x,y,p)%p
            gap=(gap+a*(2-r-pow(r,-1,p)))%p
        assert gap==(plain([1]*7)-plain(h))%p
    print("Elimination checks",8,"passed for table",k)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    orbits=classify()
    for k in (1,3):
        print("Representatives counted",orbits.pop(verify_shape(k)))
        mod_test(k)
    assert not orbits

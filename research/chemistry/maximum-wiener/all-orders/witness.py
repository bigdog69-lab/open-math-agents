"""Write and independently verify a 294-atom IPR example."""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import sys

def construct():
    from ipcaps import isolated
    from cylinder import complete
    from discs import caps
    A,=[f for f in caps(0,9) if isolated(f,0,9)]
    F=complete(0,9,14,A,A,0)
    assert len(F)==294
    edges=defaultdict(list)
    for i,f in enumerate(F):
        for e in combinations(sorted(f),2):edges[e].append(i)
    def other(x,y,i):
        a,b=edges[tuple(sorted((x,y)))]
        assert i in (a,b) and a!=b
        return b if a==i else a
    # Orient triangles consistently along their common edges. The
    # clockwise lists of adjacent triangles form the rotation system.
    T={0:tuple(F[0])}
    queue=[0]
    for i in queue:
        t=T[i]
        for x,y in zip(t,t[1:]+t[:1]):
            j=other(x,y,i)
            if j not in T:
                z,=set(F[j])-{x,y}
                T[j]=(y,x,z)
                queue.append(j)
            u=T[j]
            assert (y,x) in zip(u,u[1:]+u[:1])
    assert len(T)==len(F)
    lines=[str(len(F))]
    for i in range(len(F)):
        t=T[i]
        lines.append(' '.join(map(str,[i]+[other(x,y,i)for x,y in zip(t,t[1:]+t[:1])])))
    return '\n'.join(lines)+'\n'

def check(text):
    first,*lines=text.splitlines()
    n=int(first)
    assert n==294 and len(lines)==n
    G=[]
    for i,row in enumerate(lines):
        a,*R=map(int,row.split())
        assert a==i and len(R)==len(set(R))==3 and all(0<=v<n and v!=i for v in R)
        G.append(R)
    for i,R in enumerate(G):
        assert all(i in G[j] for j in R)
    # Every pair deletion leaves a connected graph.
    for x,y in combinations(range(n),2):
        s=next(i for i in range(3) if i not in (x,y))
        reached={s,x,y}
        queue=[s]
        for i in queue:
            for j in G[i]:
                if j not in reached:reached.add(j);queue.append(j)
        assert len(queue)==n-2
    # Rotation system on a connected graph gives a closed orientable
    # surface. Euler characteristic two certifies the sphere.
    darts={(i,j)for i,R in enumerate(G)for j in R}
    faces=Counter()
    marked=set()
    while darts:
        start=next(iter(darts))
        e=start
        F=[]
        while True:
            darts.remove(e)
            a,b=e
            F.append(b)
            e=(b,G[b][(G[b].index(a)+1)%3])
            if e==start:break
        assert len(F)==len(set(F)) and len(F)in (5,6)
        faces[len(F)]+=1
        if len(F)==5:
            assert marked.isdisjoint(F)
            marked.update(F)
    assert n-3*n//2+sum(faces.values())==2 and faces[5]==12
    counts=Counter()
    for i in range(n):
        d=[-1]*n
        d[i]=0
        queue=[i]
        for j in queue:
            for k in G[j]:
                if d[k]<0:d[k]=d[j]+1;queue.append(k)
        assert len(queue)==n
        counts.update(d[i+1:])
    assert sum(counts.values())==n*(n-1)//2
    W=sum(x*k for x,k in counts.items())
    old=859*n**3+3330*n**2+10767924*n-559139976
    assert W==529941 and old==529911*46656
    print(n,'atoms,',3*n//2,'bonds,',faces[5],'isolated pentagons,',faces[6],'hexagons')
    print(n*(n-1)//2,'pair deletions connected. Diameter',max(counts))
    print('Pairs by distance starting at 1:',*[counts[i] for i in range(1,1+max(counts))])
    print('Wiener index',W,'extrapolation',old//46656,'difference',W-old//46656)

if __name__=='__main__':
    assert __debug__
    if sys.argv[1:]==['--construct']:print(construct(),end='')
    else:
        assert len(sys.argv)==1
        check(Path(__file__).with_name('C294.txt').read_text())

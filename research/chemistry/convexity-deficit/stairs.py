"""Construct corner examples and test them by tracing the outer hexagon edges.
All coordinates are pairs of integers, with basis vectors at sixty degrees.
"""
from random import Random
from examples import D,move,deficit
def loss(a):
    r=len(a)+1
    return sum(j*(r-j)*u*(u+1)//2+j*u*sum((r-t)*v for t,v in enumerate(a,1)if j<t)
               for j,u in enumerate(a,1))
def corners(L,A):
    if len(L)==4:
        a,b,c,d=L
        L=L+[a+b-d,c+d-a]
    assert len(L)==6 and len(A)==6
    r=len(A[0])+1
    tape=[]
    for i,s in enumerate(L):
        prev=sum(j*u for j,u in enumerate(A[i-1],1))
        here=sum((r-j)*u for j,u in enumerate(A[i],1))
        assert s-prev-here>r
        tape.extend([i]*(s-prev-here))
        for j,u in enumerate(A[i],1):
            tape.extend(([(i+1)%6]*j+[i]*(r-j))*u)
    assert sum(L)==len(tape)
    return tape
def polygon(tape):
    pts=[]
    p=(0,0)
    for d in tape:
        pts.append(p)
        p=move(p,d)
    assert p==(0,0) and len(set(pts))==len(pts)
    return pts
def filled(tape):
    # Take the cells strictly outside a directed polygon edge as initial
    # exterior sites. A flood from the frame is simpler and works at corners.
    H=set(polygon(tape))
    X,Y=zip(*H)
    x0,x1,y0,y1=min(X)-1,max(X)+1,min(Y)-1,max(Y)+1
    exterior={(x0,y0)}
    queue=[(x0,y0)]
    for p in queue:
        for d in range(6):
            u=move(p,d)
            if x0<=u[0]<=x1 and y0<=u[1]<=y1 and u not in H and u not in exterior:
                exterior.add(u);queue.append(u)
    return {(x,y) for x in range(x0,x1+1) for y in range(y0,y1+1)}-exterior
def trace(H):
    # Corners in units of a third of a center bond.
    edges={}
    def pt(p,i):
        x,y=p; a,b=D[i%6]; u,v=D[(i+1)%6]
        return (3*x+a+u,3*y+b+v)
    for p in H:
        for d in range(6):
            if move(p,d) not in H:
                a,b=pt(p,d-1),pt(p,d)
                assert a not in edges
                edges[a]=b,p
    p=min(edges)
    start=p
    ids=[]
    while p in edges:
        p,c=edges.pop(p);ids.append(c)
    assert not edges and p==start
    first=next(i for i,x in enumerate(ids)if ids[i-1]!=x)
    from itertools import groupby
    return ''.join(str(len(list(g))) for _,g in groupby(ids[first:]+ids[:first]))
def check(L,A):
    r=len(A[0])+1
    tape=corners(L,A)
    clean=corners(L,[[0] for _ in range(6)])
    H=filled(tape);K=filled(clean)
    assert len(K)-len(H)==sum(map(loss,A))
    w=trace(H)
    assert len(w)==len(tape)
    v=''.join(str((d-tape[i-1]+3)%6-1) for i,d in enumerate(tape))
    assert v in w+w
    assert deficit(w)==r-1
    return len(H)
def tables():
    # Triangular-number representation formula and the loss congruence.
    from itertools import product
    from collections import Counter
    Q=256
    t=[i*(i+1)//2 for i in range(Q) if i*(i+1)//2<=Q]
    p=Counter([0])
    for _ in range(4):
        z=Counter()
        for n,k in p.items():
            for x in t:
                if x+n<=Q:z[x+n]+=k
        p=z
    for n in range(Q+1):
        assert p[n]==sum(d for d in range(1,2*n+2) if (2*n+1)%d==0)
    for m in range(2,31):
        for t in range(m):
            a=[m]*m;a[0]=1;a[-1]=t or m
            assert loss(a)%m==t
    print("Triangular representation formula through 256 and residue checks through 30 passed.")
if __name__=="__main__":
    tables()
    rng=Random(713)
    for r in range(2,9):
        sizes=[]
        for sample in range(3):
            A=[[rng.randint(1,2) for _ in range(r-1)]for _ in range(6)]
            L=[rng.randint(2*r*r+10,2*r*r+13) for _ in range(4)]
            sizes.append(check(L,A))
        print("r",r,"sizes",*sizes,flush=True)

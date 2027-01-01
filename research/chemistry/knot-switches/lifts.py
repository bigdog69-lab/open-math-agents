"""Lift a cubic lattice polygon to a family of direction words.

Python 3.10+. Vertices are integer triples. Supply the initial vertex (0,0,0)
once and omit the final duplicate. The last edge closes the curve.
"""
from collections import defaultdict
from dataclasses import dataclass
from itertools import product
import sys

if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def difference(b, a):
    return tuple(x-y for x,y in zip(b,a))


def word(vertices):
    assert len(vertices) >= 4 and vertices[0] == (0,0,0)
    assert len(vertices)==len(set(vertices))
    assert all(len(v)==3 and all(type(x) is int for x in v) for v in vertices)
    steps=[difference(vertices[(i+1)%len(vertices)],v) for i,v in enumerate(vertices)]
    assert all(sum(map(abs,e))==1 for e in steps)
    return steps


def axis(e):
    return next(i for i,u in enumerate(e) if u)


def staircase(first,last):
    # Three positive steps along each planar axis. Only the first
    # and last lie on the boundary of the three-by-three square.
    return [first,1-first,0,1,1-last,last]


@dataclass
class Family:
    n: int
    rotation: tuple
    shape: tuple
    trace: list
    # Each triple consists of the horizontal and vertical visit indices
    # in the planar trace, and the original sign of the horizontal lift.
    gates: list

    def original(self):
        return tuple(s for i,j,s in self.gates)

    def descending(self):
        choice=tuple(1 if i<j else -1 for i,j,_ in self.gates)
        reverse=sum(a!=b for a,b in zip(self.original(),choice))*2>len(choice)
        return (tuple(-s for s in choice) if reverse else choice),reverse

    def lift(self, signs):
        assert len(signs)==len(self.gates) and set(signs)<={1,-1}
        blocks={}
        for (i,_,_),s in zip(self.gates,signs):
            for dx in (-1,0,1):
                assert i+dx not in blocks and 0<i+dx<len(self.trace)
                blocks[i+dx]=(dx,s)
        w=[]
        swaps=[]
        for k,(x,y) in enumerate(self.trace):
            if k not in blocks:
                w.append((x,y,0))
                continue
            dx,s=blocks[k]
            if dx==-1:
                swaps.append((len(w),len(w)+3))
                w.append((x,y,0))
            w.append((x,y,s))
            if dx==1:
                w.append((x,y,0))
        assert len(swaps)==len(self.gates)
        return w,swaps

    def chain(self):
        target,reverse=self.descending()
        signs=list(self.original())
        yield None,self.lift(signs)[0]
        for i,s in enumerate(target):
            if signs[i]!=s:
                signs[i]=s
                w,swaps=self.lift(signs)
                yield swaps[i],w


def construct(vertices):
    n=len(vertices)
    steps=word(vertices)
    k=max(range(3),key=lambda i:sum(abs(e[i]) for e in steps))
    rotation=((k+1)%3,(k+2)%3,k)  # determinant +1
    V=[tuple(v[i] for i in rotation) for v in vertices]
    steps=word(V)
    dx,dy,dz=(sum(axis(e)==i for e in steps) for i in range(3))
    z=[v[2] for v in V]
    height=max(z)-min(z)
    assert 1<=height and 2*height<=dz and max(dx,dy)<=dz
    scale=3*(1+height)

    def project(v):
        x,y,h=v
        return scale*x+3*h,scale*y+3*h

    trace=[]
    labels=[]
    for i,v in enumerate(V):
        x,y=project(v)
        a=axis(steps[i])
        sign=steps[i][a]
        if a==2:
            before=axis(steps[i-1])
            after=axis(steps[(i+1)%n])
            first=0 if before==2 else 1-before
            last=1 if after==2 else 1-after
            path=staircase(first,last) if sign>0 else staircase(last,first)[::-1]
        else:
            path=[a]*scale
        for d in path:
            trace.append((x,y))
            labels.append((a,v[2]))
            if d==0:
                x+=sign
            else:
                y+=sign
        assert (x,y)==project(V[(i+1)%n])
    assert len(trace)==scale*(dx+dy)+6*dz

    positions=defaultdict(list)
    for i,r in enumerate(trace):
        positions[r].append(i)
    gates=[]
    for r,at in positions.items():
        if len(at)==1:
            continue
        assert len(at)==2 and all(x%3==0 for x in r)
        i,j=sorted(at,key=lambda k:labels[k][0])
        assert labels[i][0]==0 and labels[j][0]==1
        assert labels[i][1]!=labels[j][1]
        for m in at:
            assert 2<=m<len(trace)-1 and labels[m-1]==labels[m]
            assert difference(trace[m],trace[m-1])==difference(trace[m+1],trace[m])
            assert len(positions[trace[m-1]])==len(positions[trace[m+1]])==1
        gates.append((i,j,1 if labels[i][1]>labels[j][1] else -1))
    gates.sort()
    assert len(gates)<=dx*dy and 9*len(gates)<=n*n
    return Family(n,rotation,(dx,dy,dz,height),trace,gates)


def diagram(vertices):
    """Classify all projected repetitions, without using the construction."""
    xy=[v[:2] for v in vertices]
    visits=defaultdict(list)
    sides=set()
    for i,p in enumerate(xy):
        visits[p].append(i)
        q=xy[(i+1)%len(xy)]
        if p!=q:
            side=tuple(sorted((p,q)))
            assert side not in sides
            sides.add(side)
    repeats=[]
    for at in visits.values():
        if len(at)==1:
            continue
        assert len(at)==2
        i,j=at
        assert 0<i<j<len(vertices)-1
        if j==i+1:
            assert difference(xy[i],xy[i-1])==difference(xy[j+1],xy[j])
        else:
            assert difference(xy[i],xy[i-1])==difference(xy[i+1],xy[i])
            assert difference(xy[j],xy[j-1])==difference(xy[j+1],xy[j])
            repeats.append((i,j))
    return repeats


def check_bridges(vertices, swaps, count):
    starts=[i for i,j in swaps]
    assert len(starts)==len(set(starts))==count
    assert all(j==i+3 and 0<=i and j+1<len(vertices) for i,j in swaps)
    assert all(a+4<=b for a,b in zip(starts,starts[1:]))
    mids=set()
    for a in starts:
        assert vertices[a][2]==vertices[a+4][2]==0
        z=vertices[a+1][2]
        assert z in (-1,1) and z==vertices[a+2][2]==vertices[a+3][2]
        mids.add(a+2)
    assert sum(z!=0 for x,y,z in vertices)==3*count
    lifted=[(x,y) for x,y,z in vertices if z]
    assert len(lifted)==len(set(lifted))
    for i,j in diagram(vertices):
        if vertices[i][2]==0:
            mids.remove(j)
        else:
            assert vertices[j][2]==0
            mids.remove(i)
    assert not mids


def verify(family, all_signs=False):
    a,b,c,h=family.shape
    n=family.n
    C=len(family.gates)
    m=3*(1+h)*(a+b)+6*c+2*C
    assert not m%2 and 9*m<=5*n*n+54*n
    base,swaps=family.lift(family.original())
    check_bridges(base,swaps,C)
    old=None
    changed=0
    for swap,w in family.chain():
        assert len(w)==m
        current=word(w)
        if old is not None:
            i,j=swap
            assert j==i+3
            assert old[i][2]==-old[j][2]!=0
            assert old[i+1]==old[i+2] and abs(old[i+1][0])==1
            old[i],old[j]=old[j],old[i]
            assert old==current
            changed+=1
        old=current
    target,reverse=family.descending()
    assert w==family.lift(target)[0]
    assert changed*2<=C and 18*changed<=n*n
    if reverse:
        w=w[:1]+w[:0:-1]
    doubles=diagram(w)
    assert len(doubles)==C
    assert all(w[i][2]>w[j][2] for i,j in doubles)
    if all_signs:
        start=family.original()
        first=word(base)
        for t in product((-1,1),repeat=C):
            v,idx=family.lift(t)
            assert idx==swaps and len(v)==m
            ref=first.copy()
            for u,s,(i,j) in zip(start,t,swaps):
                if u!=s:
                    ref[i],ref[j]=ref[j],ref[i]
            assert word(v)==ref
    return m,C,changed,reverse


def grid(size,shift):
    """A rectangular knot diagram with the vertical strings on top."""
    from math import gcd
    assert 0<shift<size and gcd(size,shift)==1
    w=[]
    x=[0,0,0]
    def move(a,t):
        while x[a]!=t:
            w.append(tuple(x))
            x[a]+=1 if x[a]<t else -1
    for k in range(size):
        j=((k+1)*shift)%size
        move(0,j)
        move(2,1)
        move(1,j)
        move(2,0)
    assert x==[0,0,0]
    return w


def main():
    for n,s in [(5,2),(7,2),(7,3),(9,4)]:
        example=grid(n,s)
        family=construct(example)
        ans=verify(family,all_signs=len(family.gates)<=11)
        m,c,d,r=ans
        print("grid",n,s,"input",len(example),"output",m,"crossings",c,
              "swaps",d,"direction","reverse" if r else "forward")
        if n==5:
            print("crossings",family.gates)
            print("changes",[ij for ij,v in family.chain() if ij])


if __name__=="__main__":
    main()

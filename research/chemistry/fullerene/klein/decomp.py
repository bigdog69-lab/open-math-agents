"""Independent verification of the even orbit multiplicity theorem.
No Lean or other dependencies. Twelve numbered points in three regular
orbits of the Klein four-group acting by simultaneous bitwise XOR.
"""
from itertools import combinations
from collections import Counter

def pairings(u):
    if not u:
        yield ()
        return
    for i in range(1,len(u)):
        for other in pairings(u[1:i]+u[i+1:]):
            yield ((u[0],u[i]),)+other

def kind(edge):
    x,y=edge
    i,j=sorted((x//4,y//4))
    return i,j,(x^y)&3

def types(m):
    return tuple(sorted(map(kind,m)))

def split(s,even):
    # Divide the original six edges into two triples that can be doubled.
    for z in combinations(range(6),3):
        if 0 not in z: continue
        a=tuple(t for i,t in enumerate(s) if i in z)
        b=tuple(t for i,t in enumerate(s) if i not in z)
        if a in even and b in even:
            return even[a],even[b]
    # In the remaining case, take all three loops, then for each
    # loop take it with two copies of its opposite inter-orbit edge.
    loops=[t for t in s if t[0]==t[1]]
    cross=[t for t in s if t[0]!=t[1]]
    assert len(loops)==len(cross)==3
    ans=[even[tuple(loops)]]
    for i,a in enumerate(loops):
        b=cross[2-i]
        assert a[0] not in b[:2]
        ans.append(even[tuple(sorted((a,b,b)))])
    return tuple(ans)

def verify():
    matches=list(pairings(tuple(range(12))))
    assert len(matches)==len(set(matches))==10395
    even={}
    for m in matches:
        assert sorted(v for e in m for v in e)==list(range(12))
        t=types(m)
        if t[::2]==t[1::2]:even[t[::2]]=m
    counts=Counter()
    for m in matches:
        t=types(m)
        pieces=split(t,even)
        for j in pieces:
            assert all(v%2==0 for v in Counter(types(j)).values())
        assert Counter(t*len(pieces))==Counter(y for j in pieces for y in types(j))
        counts[len(pieces)]+=1
    print('Pairings',len(matches))
    print('Distinct edge multiplicity vectors',len(set(map(types,matches))))
    print('Distinct even vectors',len(even))
    print('Averages of two',counts[2])
    print('Averages of four',counts[4])
    print('Verified',sum(counts.values()))
if __name__=='__main__':verify()

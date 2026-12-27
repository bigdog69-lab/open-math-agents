"""Check the incidence-tree description and a 45-cell example.

Pass a list of files from ../shapes.py for an optional finite shape census.
Only standard Python, with assertions enabled.
"""
from itertools import combinations
from collections import Counter, defaultdict
from pathlib import Path
import sys

def corners(h):
    x,y=h
    return [(x,y,1),(x-1,y,0),(x-1,y,1),(x-1,y-1,0),(x,y-1,1),(x,y-1,0)]

def graph(H):
    adj=defaultdict(set)
    cells=defaultdict(set)
    pair=defaultdict(set)
    for h in H:
        r=corners(h)
        for a,b in zip(r,r[1:]+r[:1]):
            adj[a].add(b)
            adj[b].add(a)
            cells[a].add(h)
            pair[tuple(sorted((a,b)))].add(h)
    return adj,cells,pair

def describe(H):
    adj,cells,pair=graph(H)
    inside={a for a in adj if len(cells[a])==3}
    if any(len(adj[a]&inside)>1 for a in inside):
        return None
    pieces={frozenset({x}|(adj[x]&inside)) for x in inside}
    assert sum(map(len,pieces))==len(inside)
    node={x:c for c in pieces for x in c}
    tree={x:set() for x in pieces|H}
    borders=defaultdict(set)
    for (x,y),hs in pair.items():
        if len(hs)==1:
            assert not {x,y}&inside
            continue
        a,b=hs
        if not {x,y}&inside:
            tree[a].add(b)
            tree[b].add(a)
            borders[a].add(frozenset({x,y}))
            borders[b].add(frozenset({x,y}))
        else:
            c=node[x] if x in inside else node[y]
            if {x,y}<=inside:assert c==node[y]==node[x]
            for h in (a,b):
                tree[c].add(h)
                tree[h].add(c)
    assert sum(map(len,tree.values()))==2*(len(tree)-1)
    seen=set()
    q=[next(iter(H))]
    while q:
        a=q.pop()
        if a in seen:continue
        seen.add(a)
        q.extend(tree[a])
    assert seen==set(tree)
    for c in pieces:
        assert len(tree[c])==len(c)+2
        spokes=set()
        for x in c:spokes.update(adj[x]-c)
        assert len(spokes)==len(c)+2
        lengths=[]
        for h in tree[c]:
            r=corners(h)
            xi=[i for i,x in enumerate(r) if x in c]
            assert len(xi) in (1,2)
            if len(xi)==2:
                i,j=xi
                if (j-i)%6!=1:i,j=j,i
                assert (j-i)%6==1
            else:i=j=xi[0]
            side=[r[(j+k)%6] for k in range(1,7-len(xi))]
            assert side[0]==r[(j+1)%6] and side[-1]==r[(i-1)%6]
            assert {side[0],side[-1]}<=spokes
            lengths.append(len(side)-1)
            if len(xi)==2:
                assert not set(side)&inside
                allowed={frozenset(side[1:3])}
            else:
                a,x,y,z,b=side
                assert not {a,x,z,b}&inside
                allowed=set() if y in inside else {frozenset({x,y}),frozenset({y,z})}
            assert borders[h]<=allowed and len(borders[h])<=1
        assert sorted(lengths)==([4,4,4] if len(c)==1 else [3,3,4,4])
    for h in H:
        flat=[x for e in borders[h] for x in e]
        assert len(flat)==len(set(flat))
    return max(map(len,pieces),default=0)

def largest_layer(H):
    """Highest degree with nonzero unsigned coefficient in perm(I+z A).
    Track totals and signed coefficients independently of the cycle search.
    If the same columns have been taken, future choices are identical,
    so retaining only the largest number moved at a state is exact.
    """
    adj,cells,pair=graph(H)
    V=sorted(adj)
    ix={x:i for i,x in enumerate(V)}
    rows=[{ix[y] for y in adj[x]}|{ix[x]} for x in V]
    due=[0]*len(V)
    for i,S in enumerate(rows):
        due[max(S)]|=1<<i
    dp={0:(0,1,1)}
    for i,S in enumerate(rows):
        after={}
        for m,(deg,t,s) in dp.items():
            for j in S:
                if m>>j & 1:continue
                mask=m|(1<<j)
                if due[i]&~mask:continue
                power=deg+int(i!=j)
                prev,u,v=after.get(mask,(-1,0,0))
                if prev>power:continue
                if prev<power:u=v=0
                parity=((m>>(j+1)).bit_count()+int(i!=j and V[i][2]))%2
                after[mask]=(power,u+t,v-s if parity else v+s)
        dp=after
    assert len(dp)==1
    return len(V),dp[(1<<len(V))-1]

def census(path):
    counts=Counter()
    for line in path.read_text().splitlines():
        h,*v=map(int,line.split())
        H=set(zip(v[::2],v[1::2]))
        assert len(v)==2*h and len(H)==h
        counts[describe(H)]+=1
    print(path.name,*[counts[x] for x in (0,1,2,None)],flush=True)

if __name__=='__main__':
    if not __debug__:sys.exit('Please enable assertions')
    H={(x,0) for x in range(30)}|{(2*x,1) for x in range(15)}
    assert describe(H)==1
    n,(m,t,s)=largest_layer(H)
    assert (n,m)==(167,152) and 5*s<3*t and (t+s)%2==0
    print('comb',len(H),'vertices',n,'moved',m,'total',t,'signed',s)
    print('positive',(t+s)//2,'four_times_negative',2*(t-s))
    if len(sys.argv)>1:
        print('file no_interior isolated_only includes_pairs beyond_pairs')
        for a in sys.argv[1:]:census(Path(a))

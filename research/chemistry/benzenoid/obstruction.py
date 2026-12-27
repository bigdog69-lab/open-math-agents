"""A size-specific obstruction to a uniform packing of cycle covers.

This integer verification concerns the packing rule, not the energy claim.
Python standard library only.
"""
from collections import defaultdict


def faces(v):
    x,y,col=v
    if col:
        return {(x,y),(x+1,y),(x,y+1)}
    return {(x+1,y),(x,y+1),(x+1,y+1)}


def triangle(n):
    cells = {(a,b) for a in range(n) for b in range(n-a)}
    pts = [(a,b,i) for a in range(-1,n) for b in range(-1,n) for i in (0,1)
           if cells & faces((a,b,i))]
    rows = sorted(v for v in pts if v[2]==0)
    cols = sorted((v for v in pts if v[2]==1),key=lambda v:(v[0]+v[1],v[0]))
    adj = []
    for v in cols:
        entry = set()
        for i,w in enumerate(rows):
            shared = faces(v)&faces(w)
            if len(shared)==2 and shared&cells:
                entry.add(i)
        adj.append(sorted(entry))
    return len(cells),len(rows),adj


def determinant(a):
    """Fraction-free elimination for the positive definite Gram matrix."""
    m=[list(row) for row in a]
    previous=1
    for k in range(len(m)-1):
        pivot=m[k][k]
        assert pivot>0
        for i in range(k+1,len(m)):
            for j in range(k+1,len(m)):
                num=m[i][j]*pivot-m[i][k]*m[k][j]
                quotient,remainder=divmod(num,previous)
                assert not remainder
                m[i][j]=quotient
        previous=pivot
    return m[-1][-1]


def pairs(n,adj):
    """Two injective assignments of the same selected columns to all rows."""
    last=[max(j for j,x in enumerate(adj) if i in x) for i in range(n)]
    due=[sum(1<<i for i,k in enumerate(last) if k==j) for j in range(len(adj))]
    # A state records the rows occupied by the two matchings.
    states={(0,0):1}
    for j,nbrs in enumerate(adj):
        nxt=defaultdict(int)
        for (a,b),count in states.items():
            # No bond of either matching at this column.
            if due[j] & ~(a&b)==0:
                nxt[a,b]+=count
            # Both matchings use this column.
            for i in nbrs:
                if a>>i&1:continue
                left=a|(1<<i)
                if due[j]&~left:continue
                for k in nbrs:
                    if b>>k&1:continue
                    right=b|(1<<k)
                    if due[j]&~right:continue
                    nxt[left,right]+=count
        states=nxt
    whole=(1<<n)-1
    assert len(states)==1
    return states[whole,whole]


def test(side=8):
    h,n,adj=triangle(side)
    g=[[0]*n for _ in range(n)]
    for c in adj:
        for a in c:
            for b in c:
                g[a][b]+=1
    signed=determinant(g)
    total=pairs(n,adj)
    assert signed>0 and (total+signed)%2==0
    pos,neg=(total+signed)//2,(total-signed)//2
    print('cells',h,'vertices',n+len(adj),'moved',2*n)
    print('total',total,'signed',signed)
    print('positive',pos,'negative',neg,'required',4*neg)
    if side==8:assert (n,len(adj),h)==(45,52,36) and pos<4*neg
    return total,signed

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    test()

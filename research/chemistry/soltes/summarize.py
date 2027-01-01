"""Summarize the recomputed AT4 table and check every order, size and identity."""
from collections import Counter
import sys
groups = {c: {} for c in "GKCW"}
with open(sys.argv[1]) as rows:
    for row in rows:
        kind,*t=row.split()
        n,k,i,N,d,T,D,m,delta,*aux=map(int,t)
        assert N == n*dict(G=1,K=4,C=4,W=5)[kind]
        assert D % 2 == 0 and delta == T-D//2 and (n,k,i) not in groups[kind]
        if kind=="W":
            assert len(aux)==2 and aux[0]>0
        else:
            assert not aux and delta>0
        groups[kind][(n,k,i)]=delta
G,K,C,W=groups.values()
assert len(G)==4820 and G.keys()==K.keys() and all(i==0 for n,k,i in G)
assert len(C)==10144 and C.keys()==W.keys()
nc=Counter((n,k,0) for n,k,i in C)
assert nc.keys()<=G.keys() and Counter(nc[w] for w in G)=={0:76,1:2044,3:2700}
assert all(i>0 and i<=nc[(n,k,0)] for n,k,i in C)
assert [v for v in W if W[v]==0]==[(480,150,3)]
for kind,g in groups.items():
    print(kind,len(g),"negative",sum(v<0 for v in g.values()),"zero",sum(v==0 for v in g.values()),"positive",sum(v>0 for v in g.values()))
print("PASS",sum(map(len,groups.values())),"rows. One rim equality at (480,150,3), none at hubs.")

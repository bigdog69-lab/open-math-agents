"""Full-group invariant pairings of the four incident edges.
Input is Potočnik, Spiga, Verret AT4val, converted in anteromontonio/AT4val.
Only parse decimal edge pairs from the text. The input is never executed.
"""
from collections import defaultdict
from pathlib import Path
import gzip,re,sys,time
import igraph as ig

def data(f):
    with gzip.open(f,'rt') as a:
        first=next(a)
        assert first.strip()=='AT4val_lists={}'
        text=''
        for line in a:
            text+=line.strip()
            if text.endswith(']'):
                assert text.startswith("AT4val[")
                ns=[int(x) for x in re.findall(r"\d+",text[6:])]
                n,k=ns[:2]
                assert len(ns)==2+4*n,(n,k,len(ns),text[:85])
                edges=[(u-1,v-1) for u,v in zip(ns[2::2],ns[3::2])]
                assert all(0<=x<n and 0<=y<n and x!=y for x,y in edges)
                yield n,k,edges
                text=''
        assert not text
def get(g):
    n=g.vcount()
    G=g.automorphism_group()
    # The catalogue certifies arc transitivity. We check it here.
    nbr=[tuple(sorted(g.neighbors(i)))for i in range(n)]
    assert all(len(t)==4 for t in nbr)
    def test(y):
        i=0
        if y is None:
            root=(i,nbr[i][0]);seen={root};q=[root]
            for x,z in q:
                for p in G:
                    u=p[x],p[z]
                    if u not in seen:seen.add(u);q.append(u)
            assert len(seen)==4*n
            return
        f=[None]*n
        f[0]=y
        q=[0]
        for x in q:
            a,b=nbr[x][0],nbr[x][f[x]]
            for p in G:
                z=p[x];h=nbr[z]
                i=h.index(p[a]);j=h.index(p[b])
                t=i^j
                if f[z] is None:
                    f[z]=t;q.append(z)
                elif f[z]!=t:return None
        assert len(q)==n
        return ''.join(map(str,f))
    test(None)
    return [f for i in (1,2,3) if (f:=test(i))]
def check_dobrynin(g,X):
    # Count the 8-cycles containing each two-edge path via vertex zero.
    # Transitivity suffices to check at one vertex. A pairing is the
    # involution i -> i xor p in sorted incident-edge order.
    nbr=[tuple(sorted(g.neighbors(i)))for i in range(g.vcount())]
    def ways(u,t,r,used):
        if not r:return int(u==t)
        if u==t:return 0
        return sum(ways(v,t,r-1,used|{v}) for v in nbr[u] if v not in used)
    for i,a in enumerate(nbr[0]):
        for j,b in enumerate(nbr[0][:i]):
            opposite=int(X[2][0])==i^j
            assert ways(a,b,6,{0,a})==(7 if opposite else 1)
    print('PASS 480/150 pairing three matches the eight-cycle rule',file=sys.stderr)
if __name__=='__main__':
    start=time.time();cnt=defaultdict(int)
    for i,(n,k,edges) in enumerate(data(sys.argv[1]),1):
        g=ig.Graph(n,edges)
        assert g.is_simple() and g.is_connected()
        if i%150==0:print(i,n,k,round(time.time()-start,2),file=sys.stderr,flush=True)
        X=get(g)
        if (n,k)==(480,150):check_dobrynin(g,X)
        assert len(X)in {0,1,3}
        cnt[len(X)]+=1
        print(n,k,len(X),' '.join(str(x) for e in edges for x in e),*X)
    print(i,cnt,round(time.time()-start,3),file=sys.stderr)
    assert i==4820

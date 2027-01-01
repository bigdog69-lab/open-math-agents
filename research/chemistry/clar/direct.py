"""Direct graph calculation independent of order ideals and zeta transforms."""
from itertools import combinations,combinations_with_replacement
from functools import lru_cache
from math import comb
from collections import defaultdict
from pathlib import Path
import subprocess,sys
D=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
def corners(c):
    (x,y)=c
    return [(3*x+u+p,3*y+v+q) for (u,v),(p,q) in zip(D,D[-1:]+D[:-1])]
def valid(H):
    cells=list(H)
    seen={cells[0]}; todo=list(seen)
    for x,y in todo:
        for u,v in D:
            a=x+u,y+v
            if a in H and a not in seen:seen.add(a);todo.append(a)
    V=len({z for h in H for z in corners(h)})
    E=6*len(H)-sum((x+u,y+v) in H for x,y in H for u,v in D[:3])
    return len(seen)==len(H) and V-E+len(H)==1
def covers(H,weights=None):
    assert valid(H)
    faces={h:corners(h)for h in H}
    vertices={w for f in faces.values()for w in f}
    # Scan across the shorter dimension. Exact Python integers.
    orders=[(lambda p:p),(lambda p:p[::-1]),(lambda p:(sum(p),p[1]))]
    key=min(orders,key=lambda f:max(f(v)[0]for v in vertices)-min(f(v)[0]for v in vertices))
    loc={w:1<<j for j,w in enumerate(sorted(vertices,key=key))}
    options=defaultdict(dict)
    for h,f in faces.items():
        m=sum(loc[v] for v in f)
        options[m&-m][m]=(1,(weights or {}).get(h,1))
        for u,v in zip(f,f[-1:]+f[:-1]):
            m=loc[u]|loc[v];options[m&-m][m]=(0,1)
    @lru_cache(None)
    def calc(r):
        if not r:return (1,)
        ans=[]
        for p,(d,u) in options[r&-r].items():
            if r&p==p:
                v=calc(r^p)
                if not v:continue
                ans.extend([0]*(len(v)+d-len(ans)))
                for i,x in enumerate(v,d):ans[i]+=x*u
        return tuple(ans)
    out=calc((1<<len(loc))-1)
    calc.cache_clear()
    return out
def strip(path,n):
    left=0;ell=n
    H={(x,0)for x in range(n)}
    for y,c in enumerate(path,1):
        left-=c in 'UR'
        ell+=(c=='U')-(c=='D')
        assert ell>0
        H|={(x,y)for x in range(left,left+ell)}
    return H
def paths(t,r=1,word=''):
    if r<1 or r>t:return
    if t==1:yield word;return
    for c in "DLRU":
        yield from paths(t-1,r+(c=='U')-(c=='D'),word+c)
def direct_test(exe,L=6):
    count=0
    for t in range(1,L+1):
        for p in paths(t):
            rows=subprocess.check_output([exe,p,'3'],text=True).splitlines()
            assert len(rows)==3
            for i,z in enumerate(rows,1):
                v=tuple(map(int,z.split()))
                u=covers(strip(p,i))
                assert v==(i,)+u,(p,i,v,u)
                count+=1
    print('PASS direct strip checks',count)
def skew(a,b):
    return {(i+1,-j-1)for i,(x,y)in enumerate(zip(a,b))for j in range(y,x)}
def rook(a,b):
    r=tuple(range(len(a))); c=tuple(range(max(a)))
    result=[]
    for k in range(1+min(len(c),len(r))):
        result.append(sum(all(b[i]<=j<a[i]for i,j in zip(u,v[::-1]))
            for u in combinations(r,k) for v in combinations(c,k)))
    while result[-1]==0:result.pop()
    return result
def shift(terms):
    return tuple(sum(comb(j,k)*n for j,n in enumerate(terms))for k in range(len(terms)))
def skew_test():
    shapes=0
    for r in range(1,6):
        for u in combinations_with_replacement(range(1,6),r):
            a=u[::-1]
            for v in combinations_with_replacement(range(5),r):
                b=v[::-1]
                if b[-1]!=0 or any(j>=i for i,j in zip(a,b)) or any(i<=j for i,j in zip(a[1:],b)):continue
                H=skew(a,b)
                assert covers(H)==shift(rook(a,b))
                shapes+=1
    print("PASS connected skew shapes up to 5 by 5",shapes)
    A=skew([3]*3,[0]*3)
    w={(i,-j):(200 if i==j==1 else 7 if i+j==4 else 1)for i in range(1,4)for j in range(1,4)}
    val=covers(A,w);assert val==(20,325,324,343),val
    print('PASS weighted example',val)
    a=(8,8,8,8,8,8,7,6,5);b=(7,6,6,5,4,3,2,1,0)
    r=rook(a,b)
    assert r==[1,32,336,1420,2534,1946,658,86,3]
    assert shift(r)==covers(skew(a,b))
    print('PASS 32 cells, unweighted example',shift(r))
if __name__=='__main__':
    skew_test()
    direct_test(sys.argv[1])

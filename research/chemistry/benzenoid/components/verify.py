"""Exact checker for the local inequalities on one through nine full centers.

Reads the gzip-compressed JSON certificates in data/. No numerical solver or nonstandard package
is used here. Run with assertions enabled.
"""
import json,gzip
from pathlib import Path
from itertools import combinations, product
from collections import Counter,defaultdict
def cells(v):
    x,y,s=v
    assert s in (0,1)
    return {(x+1,y),(x,y+1),((x,y)if s else (x+1,y+1))}
def neighbor(u,v):
    return len(cells(u)&cells(v))==2
def tree(n,edges):
    seen={0}
    for _ in range(n):
        for x,y in edges:
            if x in seen or y in seen:seen.update((x,y))
    return len(seen)==n and len(edges)==n-1
def kernel(d):
    # Return a table of entries as sums of i^p t^h y_j exp(i w.phi).
    C=list(map(tuple,d['C']));ports=list(map(tuple,d['ports']))
    assert len(set(C))==len(C) and 1<=len(C)<=9
    R=set.union(*(cells(t)for t in C))
    assert sorted(R)==list(map(tuple,d['roots']))
    xmin=min(x for x,y in R)-1;xmax=max(x for x,y in R)
    ymin=min(y for x,y in R)-1;ymax=max(y for x,y in R)
    near=set(v for v in product(range(xmin,xmax+1),range(ymin,ymax+1),(0,1))if v not in C and any(neighbor(v,u)for u in C))
    assert sorted(near)==ports
    assert all(not cells(v)<=R for v in ports)
    assert all(sum(neighbor(v,u)for u in C)==1 for v in ports)
    W=C+ports;n=len(W)
    G={(i,j)for i,j in combinations(range(n),2)if i<len(C)and neighbor(W[i],W[j])}
    colors,F,V,E=d['shape']
    assert colors==[v[-1]for v in W] and tree(n,F)
    B=set(map(tuple,F));assert B<=G and len(B)==n-1
    A=[defaultdict(list)for _ in range(n)]
    for i in range(n):A[i][i].append((0,0,0,0))
    for i,j in F:
        for x,y in [(i,j),(j,i)]:A[x][y].append((1,1,0,0))
    bycell={tuple(r):args for r,*args in d['plan']}
    assert len(bycell)==len(d['plan'])
    L=0;variables=[];blocks=[]
    for r in sorted(R):
        corner=[i for i,v in enumerate(W) if r in cells(v)]
        u=[i for i in corner if i>=len(C)]
        if not u:
            assert len(corner)==6 and r not in bycell
            continue
        i,j,l,a,b,c=bycell[r]
        assert u==[i,j] and l==6-len(corner) and 0<=l<=3
        if l==0:assert a==b==c==0
        if l==1:
            assert a==b==c>0;variables.append(c)
        if l>=2:
            variables.extend([a,b,c])
            block=next(bk for bk in d['blocks'] if bk[:3]==[a,b,c])
            assert (block[3]>0)==(l==3)
            if block[3]:variables.append(block[3])
            blocks.append(block)
        if l:
            A[i][i].append((0,2,a,0));A[j][j].append((0,2,b,0))
        assert E[L]==[i,j,(-c if l>=2 else c)]
        for x,y,s in ((i,j,1),(j,i,-1)):
            A[x][y].append(((1-l)%4,2 if l else 1,c,s*3**L))
        L+=1
    assert blocks==d['blocks'] and sorted(variables)==list(range(1,d['vars']+1))
    assert len(bycell)==L
    for i,j in sorted(G-B):
        assert E[L]==[i,j,0]
        A[i][j].append((1,1,0,3**L));A[j][i].append((1,1,0,-3**L));L+=1
    assert L==len(E)==len(R)
    assert [sorted(k for p,h,k,w in A[i][i]if k)for i in range(len(C),n)]==V
    return A
def determinant(d):
    A=kernel(d);out=Counter();size=len(A);terms=0
    # Pick the smallest unused vertex. Grow its directed cycle until it
    # returns there. Its permutation sign is -1 for each edge except the last.
    def walk(free,start,i,p,h,m,w):
        nonlocal terms
        for j,row in A[i].items():
            more=j!=start
            bit=1<<j
            if more and not (free&bit):continue
            for q,g,k,y in row:
                arg=p+q
                load=m+(1<<(2*(k-1)) if k else 0)
                if more:walk(free-bit,start,j,arg+2,h+g,load,w+y)
                elif free:
                    low=free&-free;b=low.bit_length()-1
                    walk(free-low,b,b,arg,h+g,load,w+y)
                else:
                    assert arg%2==0
                    terms+=1
                    if w+y:out[h+g,load,w+y]+=1-arg%4
    walk(2**size-2,0,0,0,0,0,0)
    B=Counter()
    for (h,m,z),v in out.items():
        if not v:continue
        assert out[h,m,-z]==v
        w=[]
        for _ in d['shape'][3]:
            w.append((z+1)%3-1);z=(z-w[-1])//3
        assert z==0 and any(w)
        if next(j for j in w if j)<0:continue
        y=tuple(i+1 for i in range(d['vars']) for _ in range((m>>(2*i))&3))
        B[h,y,tuple(w)]+=v
    for a,b,c,e in d['blocks']:
        if not e:continue
        D=Counter()
        for (h,m,w),v in B.items():
            if a in m and b in m:
                k=list(m);k.remove(a);k.remove(b)
                for extra in ([c,c],[e]):D[h,tuple(sorted(k+extra)),w]+=v
            else:D[h,m,w]+=v
        B=D
    return terms,{t:a for t,a in B.items()if a}
def key(t):return (t[0],tuple(t[1]),tuple(t[2]))
def code(w):
    z=0
    for j in w:z=9*z+j
    return z
def expand(record,T):
    # The compressed form omits every monomial. Reconstruct them from
    # the independently recomputed expansion, ordered by frequency then
    # by degree and monomial for positive terms, and lexicographically
    # for negative terms. All indices are bounds-checked.
    P=sorted(t for t,v in T.items() if v>0)
    P.sort(key=lambda t:t[2])
    N=sorted(t for t,v in T.items() if v<0)
    rows=record['rows']
    assert len(rows)==len(N)
    for k,(paths,cover) in zip(N,rows):
        index={}
        funds=[]
        for row in cover:
            assert 2<=len(row)<=3
            z,a=row[:2]
            ids=[a] if len(row)==2 else [a,a+row[2]]
            assert all(0<=i<len(P) for i in ids)
            group=[P[i] for i in ids]
            w=group[0][2]
            index.setdefault(w,len(index)+1)
            funds.append((z,group))
        codes=list(map(code,index))
        parts=[]
        for row in paths:
            assert 2<=len(row)<=4
            assert all(0<abs(i)<=len(codes) for i in row[1:])
            parts.append((row[0],[codes[abs(i)-1]*(1 if i>0 else -1) for i in row[1:]]))
        yield k,parts,funds

def check(record):
    d=record['shape']
    total,T=determinant(d)
    def dominates(m,group):
        gain=0
        n=len(group)
        assert n in (1,2)
        assert n*m[0]==sum(t[0]for t in group)
        supply=Counter(m[1]*n)
        demand=Counter(j for t in group for j in t[1])
        for a,b,c,e in d['blocks']:
            if e:
                extra=supply[e]-demand[e];assert extra>=0
                supply[a]+=extra;supply[b]+=extra
            need=max(0,demand[a]-supply[a])+max(0,demand[b]-supply[b])
            if e:
                need=max(0,demand[a]-supply[a],demand[b]-supply[b])
                gain+=supply[c]-demand[c]-2*need
            if need:
                assert supply[c]>=demand[c]+2*need
                supply[c]-=2*need
                supply[a]=max(supply[a],demand[a]);supply[b]=max(supply[b],demand[b])
        assert not demand-supply
        assert gain>=0
        return 2**(gain//2)
    from fractions import Fraction
    neg={t for t in T if T[t]<0}
    pos={t:Fraction(a)for t,a in T.items()if a>0}
    paths=paired=singles=0
    packets=record['packs'] if 'packs' in record else [(record['unit'],expand(record,T))]
    for unit,items in packets:
        assert type(unit)==int and unit>0
        for k,parts,funds in items:
            t=key(k);neg.remove(t)
            paid=Counter();used=Counter();links={}
            for z,Y in funds:
                assert type(z)==int and z>0
                group=[key(q)for q in Y]
                bonus=dominates(t,group)
                w=group[0][2];s=code(w)
                assert s>0 and all(q[2]==w for q in group)
                assert s not in links or links[s]==w
                links[s]=w
                if len(group)==2:paired+=1
                else:singles+=1
                paid[s]+=z
                for q in group:
                    pos[q]-=Fraction(z,len(group)*unit*bonus)
                    assert pos[q]>=0
            cover=0
            for z,p in parts:
                assert type(z)==int and z>0 and 1<=len(p)<=3
                paths+=1;cover+=z
                v=[0]*len(t[2])
                for c in p:
                    assert type(c)==int and c!=0
                    w=links[abs(c)]
                    used[abs(c)]+=z*len(p)
                    v=[q+(j if c>0 else -j)for q,j in zip(v,w)]
                assert tuple(v)==t[2]
            assert cover==-unit*T[t] and paid==used
    assert not neg
    print('PASS',len(d['C']),record['id'],'terms',total,'frequencies',len(T),'negative',sum(x<0 for x in T.values()),'paths',paths,'single',singles,'paired',paired,flush=True)
    return total,sum(x<0 for x in T.values())

# The enumeration grows both orientations at the origin. It never uses the
# certificate data to choose which sets occur or which extensions are made.
def corners(r):
    a,b=r
    return {(a-1,b,s) for s in (0,1)} | {(a,b-1,s) for s in (0,1)} | {(a,b,1),(a-1,b-1,0)}
def adjacent(v):
    N={w for r in cells(v) for w in corners(r) if neighbor(w,v)}
    assert len(N)==3
    return N
def dihedral(C,k,flip):
    def cell(r):
        a,b=r
        if flip:a,b=b,a
        for _ in range(k):a,b=-b,a+b
        return a,b
    def vertex(v):
        S={cell(r) for r in cells(v)}
        a=min(x for x,y in S);b=min(y for x,y in S)
        u=a,b,int((a,b) in S)
        assert cells(u)==S
        return u
    B=list(map(vertex,C))
    x,y,_=min(B)
    return tuple(sorted((a-x,b-y,s) for a,b,s in B))
def representative(C):
    return min(dihedral(C,k,flip) for k in range(6) for flip in range(2))
def classify():
    rooted={frozenset({(0,0,s)}) for s in (0,1)}
    allowed=[]
    for m in range(1,10):
        free={representative(C) for C in rooted}
        keep=[]
        for C in sorted(free):
            R=set.union(*(cells(v) for v in C))
            if any(cells(p)<=R for v in C for p in adjacent(v) if p not in C):continue
            keep.append(C)
        print('size',m,'rooted',len(rooted),'free',len(free),'closed',len(keep),flush=True)
        for j,C in enumerate(keep):allowed.append((m,j,C))
        if m<9:
            rooted={A|{p} for A in rooted for v in A for p in adjacent(v) if p not in A}
    return allowed
def geometry(d,C):
    assert list(map(tuple,d['C']))==list(C)
    assert all(v in corners(r) for v in C for r in cells(v))
    R=set.union(*(cells(v) for v in C))
    roots={tuple(sorted((r,s))) for v in C for r,s in combinations(cells(v),2)}
    assert roots=={tuple(sorted((r,s))) for r,s in combinations(R,2) if corners(r)&corners(s)}
    ports={p for v in C for p in adjacent(v) if p not in C}
    assert all(len(cells(p)&R)==2 for p in ports)
    assert all(len(adjacent(p)&set(C))==1 for p in ports)
    assert {v for r in R for v in corners(r) if cells(v)<=R}==set(C)
    # Each face is either internal or has the indicated single outer arc.
    for r in R:
        ring=corners(r)
        assert len(ring)==6 and all(len(adjacent(v)&ring)==2 for v in ring)
        center=ring&set(C)
        assert center
        if center==ring:
            assert not ring&ports
            continue
        assert len(center)<=4
        outer=ring-center
        ends={p for p in outer if adjacent(p)&center}
        assert len(ends)==2 and ends==ring&ports
        assert sum(len(adjacent(v)&center) for v in outer)==2
        assert all(len(cells(v)&R)==1 for v in outer-ends)
    return True

def read(path):
    obj=json.loads(gzip.decompress(path.read_bytes()))
    def integral(x):
        if isinstance(x,dict):return all(map(integral,x.values()))
        if isinstance(x,list):return all(map(integral,x))
        return type(x) is int
    assert integral(obj)
    return obj
def main():
    if not __debug__:raise RuntimeError('Assertions required')
    cases=classify()
    files=Path(__file__).resolve().parent/'data'
    sources={f'C{m}-{j}.json.gz':(m,j,C) for m,j,C in cases}
    report=[]
    def order(pair):
        m,j,_=pair[1]
        return (m,j==0 if m==9 else False,j)
    for name,(m,j,C) in sorted(sources.items(),key=order):
        obj=read(files/name)
        assert obj['id']==j
        assert geometry(obj['shape'],C)
        report.append(check(obj))
    assert set(sources)=={p.name for p in files.glob('*.json.gz')}
    print('Checked',len(report),'geometries and matrices,',sum(v[0] for v in report),
          'determinant terms,',sum(v[1] for v in report),'negative coefficients.')
if __name__=='__main__':main()

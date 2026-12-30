"""Standalone exact audit of the straight and bent H1 certificates.
Run python3 verify.py in this directory. No third-party packages are used.
The signed matrices below are the ungauged ones in damred's H1 declarations.
Each edge is (row, column, signed variable, imaginary). Variable 0 denotes x.
"""
from collections import Counter
from pathlib import Path
import json

def data(k):
    if k==49:
        return (
            [(0,1),(0,3),(0,8),(1,4),(1,6),(2,3),(2,7),(2,9),(3,5)],
            [(1,4),(4,5),(2,8),(6,12),(9,11),(11,13)],
            [(4,6,-3,0),(4,5,4,0),(5,7,-7,1),(6,8,-10,1),(8,9,11,0),(7,9,-14,0)],
            [(1,2,3,15),(5,6,7,0),(8,9,10,0),(12,13,14,16)])
    assert k==52
    return ([(0,2),(0,3),(0,5),(1,2),(1,6),(1,9),(2,4),(3,7),(3,8)],
            [(1,4),(2,7),(5,10),(8,13),(14,),(11,)],
            [(4,5,-3,1),(4,6,-6,1),(5,7,-9,1),(8,9,0,1),(6,9,-12,0),(7,8,-15,0)],
            [(1,2,3,0),(4,5,6,0),(7,8,9,0),(10,11,12,16),(13,14,15,17)])

def opposite(w):
    return tuple(-i for i in w)

def canon(w):
    return max(tuple(w),opposite(w))

def expand(k):
    # Multiply rows one at a time using a column mask. Retain separate
    # orientations through the end, including exact powers of i.
    fixed,diag,special,_=data(k)
    rows=[[(i,0,0,0,0)] for i in range(10)]
    for i,j in fixed:
        rows[i].append((j,1,1,0,0))
        rows[j].append((i,1,1,0,0))
    for i,vs in enumerate(diag,4):
        for a in vs:
            rows[i].append((i,0,2,a,0))
    for s,(i,j,b,im) in enumerate(special,1):
        u=im+2*int(b<0)
        rows[i].append((j,u,2 if b else 1,abs(b),s))
        rows[j].append((i,u,2 if b else 1,abs(b),-s))
    acc=Counter({(0,0,0,(),(0,)*6):1})
    for row in rows:
        new=Counter()
        for (mask,im,d,m,w),c in acc.items():
            if not c:continue
            for j,s,h,t,z in row:
                if mask & (1<<j):continue
                parity=(mask>>(j+1)).bit_count()+(im+s)//2
                u=list(w)
                if z:u[abs(z)-1]+=1 if z>0 else -1
                y=tuple(sorted(m+(t,))) if t else m
                new[mask|(1<<j),(im+s)%2,d+h,y,tuple(u)]+=c*(-1)**parity
        acc=new
    out=Counter()
    for (mask,im,d,m,w),c in acc.items():
        if not c:continue
        assert mask==1023 and im==0
        assert acc[mask,im,d,m,opposite(w)]==c
        if w>opposite(w):out[d,m,w]=c
    return out

def simplify(k,A):
    for a,b,c,e in data(k)[3]:
        if not e:continue
        B=Counter()
        for (d,m,w),v in A.items():
            if a in m and b in m:
                r=list(m)
                r.remove(a)
                r.remove(b)
                for add in [[c,c],[e]]:
                    B[d,tuple(sorted(r+add)),w]+=v
            else:B[d,m,w]+=v
        A=Counter({a:b for a,b in B.items() if b})
    return A

def rules(k):
    groups=data(k)[3]
    half={c for a,b,c,e in groups if e}
    R=[((j,),(),2 if j in half else 1) for j in range(1,1+max(z[-1] for z in groups))]
    R.extend(((c,c),(v,),1) for a,b,c,e in groups for v in (a,b))
    R.extend(((c,c),(a,b),1) for a,b,c,e in groups if e)
    R.extend(((e,),(a,b),1) for a,b,c,e in groups if e)
    return R

def check(k):
    raw=expand(k)
    A=simplify(k,raw)
    C=json.loads(Path(__file__).with_name(f'pay{k}.json').read_text())
    assert C['k']==k
    S=C['scale']
    assert type(S) is int and S>0
    def natural(v):return type(v) is int and v>=0
    def angle(w):
        assert len(w)==6 and all(type(x) is int for x in w)
        return tuple(w)
    def mul(a,b):
        return (a[0]+b[0],tuple(sorted(tuple(a[1])+tuple(b[1]))))
    L=Counter({z:S*v for z,v in A.items()})
    count=sum(v<0 for v in L.values())
    R=rules(k)
    for c,(d,m,w),parts in C['waves']:
        # D(u+v) <= 2 D(u) + 2 D(v), D(t) = 1 - cos(t).
        assert natural(c) and len(parts)==2 and natural(d)
        assert angle(w)==tuple(x+y for x,y in zip(*map(angle,parts)))
        L[d,tuple(m),canon(w)]+=c
        for b in parts:L[d,tuple(m),canon(b)]-=2*c
    for c,(d,m,w),dest,path in C['charges']:
        w=canon(angle(w))
        assert natural(c) and natural(d) and len(dest) in (1,2)
        start=d,tuple(m)
        z=start if len(dest)==1 else mul(start,start)
        fac=1
        for i,h,t in path:
            assert natural(i) and natural(h)
            a,b,f=R[i]
            assert z==mul((h,t),(0,a))
            fac*=f
            z=mul((h,t),(0,b))
        L[d,tuple(m),w]+=c
        for (u,p),v in dest:
            assert natural(v) and natural(u)
            L[u,tuple(p),w]-=v
        (j,m1),q=dest[0]
        if len(dest)==1:
            assert z==(j,tuple(m1)) and c==fac*q
        else:
            # M^2 <= UV gives 2 M <= U + V.
            (l,m2),r=dest[1]
            assert z==mul((j,m1),(l,m2)) and q==r and c==2*q
    assert min(L.values())>=0
    positive=sum(c>0 for c in L.values())
    print('straight' if k==49 else 'bent', 'paired',len(raw),'simplified',len(A),
          'negative',count,'scale',S,'chords',len(C['waves']),
          'means',sum(len(t[2])==2 for t in C['charges']),
          'single',sum(len(t[2])==1 for t in C['charges']),
          'positive',positive,'remaining negative',sum(c<0 for c in L.values()))
    return raw,L

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O so assertions are active.')
    for example in (49,52):
        check(example)

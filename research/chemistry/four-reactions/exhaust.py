"""Enumerate all eligible reaction families, without assuming they admit Hopf.
Only the comparisons with the published list use rows.tsv.
"""
from fractions import Fraction
from itertools import combinations
from collections import Counter
from math import gcd
from rows import complex_pair, load, row_group
if not __debug__: raise SystemExit("Keep assertions enabled.")

def primitive(A,B):
    x,y=A
    u,v=B
    g=gcd(u-x,v-y)
    return x,y,(u-x)//g,(v-y)//g

def swap(R):
    return tuple(sorted((b,a,v,u) for a,b,u,v in R))

def key(R):
    return min(tuple(sorted(R)),swap(R))

def code(row):
    return tuple(primitive(*map(complex_pair,r.split(">"))) for r in row)

def det(U,V):
    return U[2]*V[3]-U[3]*V[2]

def rays(R):
    # A rank-two matrix with at most four columns, all primitive nonzero.
    # The positive dependence cone is pointed and has dimension at most two.
    n=len(R)
    if not any(det(a,b) for a,b in combinations(R,2)): return []
    result=[]
    for i,j in combinations(range(n),2):
        a,b=R[i],R[j]
        if a[2]+b[2]==0 and a[3]+b[3]==0:
            f=[0]*n
            f[i]=f[j]=1
            result.append(f)
    for i,j,k in combinations(range(n),3):
        a,b,c=R[i],R[j],R[k]
        w=det(b,c),det(c,a),det(a,b)
        if min(w)>0 or max(w)<0:
            f=[0]*n
            f[i],f[j],f[k]=(abs(x)//gcd(*w) for x in w)
            result.append(f)
    if not result or min(map(sum,zip(*result)))==0:return []
    assert len(result)==n-2 and n in (3,4)
    return result

def jac(R,f):
    assert all(sum(w*r[j] for w,r in zip(f,R))==0 for j in (2,3))
    return tuple(sum(w*r[i]*r[j] for w,r in zip(f,R))
                 for j in (2,3) for i in (0,1))

def possible(R,f):
    # Interpolate between the two rays on the open unit interval.
    A=jac(R,f[0])
    B=jac(R,f[-1])
    d=[b-a for a,b in zip(A,B)]
    a,b,c,e=A
    u,v,w,z=d
    L=a*e-b*c
    M=a*z+e*u-b*w-c*v
    N=u*z-v*w
    cut=sorted({Fraction(0),Fraction(1)}|
               {Fraction(-A[j],d[j]) for j in (1,2)
                if d[j] and A[j]*B[j]<0})
    for left,right in zip(cut,cut[1:]):
        mid=(left+right)/2
        if (b+v*mid)*(c+w*mid)>=0:continue
        pts=[left,right]
        if N<0 and left<Fraction(-M,2*N)<right:pts.append(Fraction(-M,2*N))
        if max(L+t*M+t*t*N for t in pts)>0:return True
    return False

def generate():
    complexes=[(j,n-j) for n in range(4) for j in range(n+1)]
    start=(2,0,1,0)
    pool={primitive(a,b) for a in complexes if sum(a)<=2
          for b in complexes if a!=b}-{start}
    print("Distinct primitive arrows",1+len(pool))
    seen=set()
    counts=Counter()
    kept={}
    for n in (2,3,4):
        for rest in combinations(sorted(pool),n-1):
            R=(start,)+rest
            if not any(r[:2]==(1,1) for r in R):continue
            if not all(any(r[j]==0 and r[j+2]>0 for r in R)for j in (0,1)):continue
            K=key(R)
            if K in seen:continue
            seen.add(K)
            counts[n,"tested"]+=1
            f=rays(R)
            if not f:continue
            counts[n,"positive flux"]+=1
            if not possible(R,f):continue
            counts[n,"retained"]+=1
            kept[K]=R
    for n in (2,3,4):
        print(n,"arrows, tested / positive flux / retained",
              *(counts[n,j] for j in ("tested","positive flux","retained")))
    return kept

def others():
    auto="2X>3X"
    out={}
    for p in ("X","X+Y","X+2Y","2X+Y","3X"):
        row=(auto,"0>Y","X+Y>0","2Y>"+p)
        out[key(code(row))]="J"
    for p in ("X+Y","X+2Y","2X+Y"):
        for j in ("2X","3X"):
            row=(auto,"0>"+p,"2X>X","X+Y>"+j)
            out[key(code(row))]="K"
    out[key(code((auto,"Y>X+2Y","2X>Y","X+Y>X"))) ]="L"
    assert len(out)==12
    return out

if __name__=="__main__":
    allfamilies=generate()
    table=load()
    hopf={key(code(r)):n for n,r in table.items() if row_group(r)!="axis"}
    extra=others()
    assert len(hopf)==92 and not hopf.keys()&extra.keys()
    assert set(allfamilies)==hopf.keys()|extra.keys(),(len(allfamilies),
        list(set(allfamilies)-hopf.keys()-extra.keys())[:3])
    print("Exact set match",len(allfamilies),"families")
    print("Numbered list",dict(sorted(Counter(row_group(table[i]) for i in hopf.values()).items())))
    print("Additional families",dict(sorted(Counter(extra.values()).items())))

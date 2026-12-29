"""Exact orbit coordinates, scalar tests and fixed direct Fischer tests."""
from flint import fmpz_mat, fmpz_poly
from itertools import combinations_with_replacement as upper
from functools import lru_cache
from functools import cache
from itertools import product,permutations
from math import comb,factorial as fac,prod,lcm,gcd
from fractions import Fraction as F
import numpy as np
import sys,time

from flint import fmpz_mpoly_ctx

@cache
def mf(w):
    return prod(fac(x) for x in w)

def triples(n):
    for a in range(n+1):
        for b in range(n+1-a):
            yield a,b,n-a-b

@cache
def tabs(r,c):
    assert sum(r)==sum(c)
    def gen():
        for x in range(max(0,r[0]-c[1]-c[2]),min(r[0],c[0])+1):
            for y in range(max(0,r[0]-x-c[2]),min(c[1],r[0]-x)+1):
                z=r[0]-x-y
                a,b,k=c[0]-x,c[1]-y,c[2]-z
                for u in range(max(0,r[1]-b-k),min(a,r[1])+1):
                    for v in range(max(0,r[1]-u-k),min(b,r[1]-u)+1):
                        w=r[1]-u-v
                        yield x,y,z,u,v,w,a-u,b-v,k-w
    return tuple(gen())

@cache
def tables(m):return tabs(m,m)

def syms(t,odd=True):
    for R,C in product([(0,1,2),(1,0,2)],repeat=2):
        s=(-1)**(R[0]+C[0]) if odd else 1
        yield tuple(t[3*i+j]for i in R for j in C),s
        yield tuple(t[3*j+i]for i in R for j in C),s

ctx=fmpz_mpoly_ctx.get(('a','b','c','d'))
X=ctx.gens()
one=ctx.constant(1)
zero=ctx.constant(0)
a,b,c,d=X
M=(a,b,one,c,d,one,one,one,one)
C=(d-one,one-c,c-d,one-b,a-one,b-a,b-d,c-a,a*d-b*c)
det=a*d-b*c+b+c-a-d
@cache
def power(col,idx,n):return (C if col%2 else M)[idx]**(n*(1+col//2))

@cache
def sym(col,i,j):
    # Coefficient of z^i in the product over columns (M^T z)_k^{j_k}.
    if sum(i)==0:return one
    row=max(range(3),key=i.__getitem__)
    r=list(i);r[row]-=1;r=tuple(r)
    ans=zero
    for k in range(3):
        if not j[k]:continue
        c=list(j);c[k]-=1
        ans=ans+j[k]*power(col,3*row+k,1)*sym(col,r,tuple(c))
    return ans//i[row]

def shapes(m):
    for h in range(min(m)+1):
        for v in range((sum(m)-3*h)//2+1):
            u=sum(m)-2*v-3*h
            di=tuple(max(0,t-v-h) for t in m)
            dj=tuple(max(0,v+h-t) for t in m)
            r=v-sum(dj)
            if r<0:continue
            assert u-sum(di)==r
            yield h,v,u,di,dj,r

def harmonic(di,dj,r):
    IJ=[]
    for t in triples(r):
        i=tuple(x+y for x,y in zip(di,t))
        j=tuple(x+y for x,y in zip(dj,t))
        q=[(-1)**t[2]*comb(t[2],k-t[0]) if 0<=k-t[0]<=t[2] else 0 for k in range(r+1)]
        IJ.append((i,j,mf(i)*mf(j),q))
    return IJ

def test_polys(h,di,dj,r):
    ij=harmonic(di,dj,r)
    n=r+1
    common=lcm(*(v[2]for v in ij))
    # Use simultaneous permutation symmetry of M and cofactor slots.
    blocks=[[zero for _ in range(n)] for _ in range(n)]
    for ai,aj,pa,ca in ij:
        for bi,bj,pb,cb in ij:
            f=sym(False,ai,bi)*sym(True,aj,bj)*(common//pb)
            for row in range(n):
                if not ca[row]:continue
                for col in range(row,n):
                    if cb[col]:blocks[row][col]=blocks[row][col]+(ca[row]*cb[col])*f
    dh=det**h
    for row in range(n):
        for col in range(row,n):
            yield row,col,(blocks[row][col]*dh).to_dict()

def primitive(x):
    g=gcd(*(int(a) for a in x.flat))
    if g>1:return x//g
    return x

def signature(m,t):
    return int(t[0]),int(t[1]),int(t[3]),int(t[4])

class Moment:
    def __init__(self,p,q,d):
        self.p=p;self.q=q;self.d=d
        assert (p%2==1 or q%2==1) and q>=1 and p+q<=d
        m=self.m=(p,p,q)
        orbits={}
        self.reps=[]
        for t in tables(m):
            if t in orbits:continue
            orb=set(syms(t,p%2==1))
            if (t,-1)in orb:
                for v,_ in orb:orbits[v]=(0,0)
            else:
                for v,s in orb:orbits[v]=(len(self.reps),s)
                self.reps.append(t)
        self.O=orbits
        self.n=len(self.reps)
        self.zero=np.zeros(self.n,dtype=object)
        self.one=self.at(lambda t:int(t[0]==p and t[4]==p))
        self.F=self.at(lambda t:int(t[0]==p))
        self.ps=[];self.eq=[];self.ineq=[]; self.scales={}
    def at(self,fn):
        A=self.zero.copy()
        for t,(i,s) in self.O.items():
            if s:A[i]+=s*fn(t)
        return A
    def c(self,k,i=1):
        j=3-i
        return self.at(lambda t:(-1)**k if t[3*i]==k and t[4*j]==self.m[j] else 0)
    def h(self,k,i=1):
        j=3-i
        return self.at(lambda t:(-1)**k if t[3*i]==k and t[3*j]==0 else 0)
def Y(p,q,d):
    a=p//2;b=q//2;c=(d-p-q)//2
    return F(fac(a+b)*fac(b+c)*fac(c+a),fac(a)*fac(b)*fac(c)*fac(a+b+c))

def inds(j):
    return upper(range(j),2)

def kept(a):
    p=a.p
    return [i for i,t in enumerate(a.reps) if p not in (t[2],t[5],t[6],t[7])]

@lru_cache(None)
def invC(p,q):
    M=fmpz_mat([[sum((-1)**s*comb(p-j,s)*comb(q-j,s)*comb(j,i-s) for s in range(i+1)) for j in range(p+1)] for i in range(p+1)])
    R=M.inv()
    out=[]
    for row in R.tolist():
        k=lcm(*(int(x.denominator) for x in row))
        out.append([int(x.numerator)*(k//int(x.denominator))for x in row])
    return np.array(out,dtype=object)
def Ypol(a,b):
    if a>b:return Ypol(b,a)
    A=comb(a//2+b//2,a//2)
    B=1
    for i in range(1,a//2+1):
        A*=fmpz_poly([34-a-b+2*i,1])
        B*=fmpz_poly([34-2-a+1+2*i,1])
    A,B=fmpz_poly([1])*A,fmpz_poly([1])*B
    assert F(int(A[0]),int(B[0]))==Y(a,b,34),(a,b,A,B)
    return A,B
def polyset(a):
    tags,kind='VZU','C'
    assert a.p<=a.q and a.p%2==a.q%2==1 and a.p+a.q<=34
    p,q=a.p,a.q
    target,den=Ypol(p,q)
    T=a.c(p-1,2)
    V=sum((-1)**k*(p-k)*a.c(k)for k in range(p))
    U=-a.at(lambda t:int(t==(0,1,p-1,1,p-1,0,p-1,0,q-p+1)))
    Z=a.at(lambda t:int(t[0]==1 and t[1]==0 and t[3]==0))
    def pair(f,g,A,B):
        D=A.gcd(B)
        A,B=A//D,B//D
        return np.array([int(A[j])*f-int(B[j])*g for j in range(1+max(A.degree(),B.degree()))],dtype=object)
    h=q-p+1
    if 'V' in tags:
        Yv,Hv=Ypol(2*p-1,h)
        yield 'V',pair(V,T,Yv*den,target*Hv)
    if 'U' in tags:yield 'U',np.array([T-U],dtype=object)
    if 'Z' in tags:yield 'Z',pair(T,Z,*Ypol(p,h))
    for i in (1,2):
        B=[pair(a.h(k,i),a.c(k,i),den,target)for k in range(p+1)]
        for k in range(1,(p//2+1 if i==1 else p)):
            yield (i,k),B[k]
        if 'C'in kind:
            for j,v in enumerate(invC(p,a.m[i])):
                if i==1 and j%2==0:continue
                yield ('C',i,j),sum(z*w for z,w in zip(v,B))
    yield 'goal',pair(a.F,a.one,den,target)

def scalars(a):
    keep=kept(a)
    seen=set()
    for key,B in polyset(a):
        C=B[:,keep]
        if not C.any():continue
        C=primitive(C)
        code=tuple(C.flatten().tolist())
        if code in seen:continue
        seen.add(code)
        yield key,1,[fmpz_mat([row])for row in C.tolist()]
    assert key=='goal' and C.any()

def fixed(a,plan):
    # Pair the matrix coefficients of harmonic vectors with the moment
    # polynomial, then apply the integer congruence and a positive rescaling.
    p,q=a.p,a.q
    keep=kept(a)
    n=len(keep)
    ix={h:i for i,h in enumerate(keep)}
    loc={signature(a.m,t):(ix[i],s*mf(t))for t,(i,s)in a.O.items()if s and i in ix}
    shapes_here={(-1,h,v,u):(di,dj,r)for h,v,u,di,dj,r in shapes(a.m)}
    for key,W,scale in plan:
        key=tuple(key)
        _,h,v,u=key
        di,dj,r=shapes_here[key]
        assert type(scale) is int and scale>0
        assert W and all(len(w)==r+1 and all(type(x)is int for x in w)for w in W)
        raw=[]
        for i,j,terms in test_polys(h,di,dj,r):
            row=[0]*n
            for t,b in terms.items():
                if t in loc:
                    l,z=loc[t]
                    row[l]+=int(b)*z
            raw.append(row)
        V=fmpz_mat([[w[i]*y[j]+(i!=j)*w[j]*y[i] for i,j in inds(r+1)]
                    for b,w in enumerate(W)for y in W[b:]])
        H=V*fmpz_mat(raw)
        Q=H/scale
        assert Q*scale==H
        yield key,len(W),[Q]
    sym.cache_clear()

"""Exact checks of the interval construction. Python 3, standard library only.
Run without -O. These examples check the formulas, not the infinite ranges.
"""
from fractions import Fraction as F
from math import comb as C, factorial as fac, lcm
from functools import lru_cache
import sys

SCALE=1024

def weights(k,a):
    z={}
    w={}
    for d in range(2,k+1):
        s=d//2
        for x in range(k+1-d):
            y=x+d
            t=k-y
            adj=2*C(x,3)*F(t+s+1,a)
            b=(F(1,y-1)+F(s*(2*s-1),t+s))/2
            z[x,y]=F(1) if d%2 else b-x+adj
            w[x,y]=C(y,x)*F(fac(t+s),fac(t)*y*a**s)*z[x,y]
    for x in range(k):
        w[x,x+1]=z[x,x+1]=1-sum(val for (p,r),val in w.items() if p<=x<r and r-p>=2)
    return w,z

def coefficients(k,a,w):
    ind=range(k+1)
    D=[F(C(a+q,q),C(k,q)) for q in ind]
    A=[[F() for _ in ind] for _ in ind]
    # Collect coefficients of T in (9.6). Combine the interval endpoint
    # sums within each binomial transform to keep cubic arithmetic cost.
    B=[[F() for _ in ind] for _ in ind]
    for (p,r),v in w.items():
        A[r][r]+=v
        A[r][p]-=v/C(r,p)
        for j in range(p):
            A[j][p]+=(-1)**(p-j)*C(p,j)*F(r-p,r-j)*v
        for q in range(p+1,r+1):
            B[p][q]+=C(r,q)*v/C(r,p)
    for q in ind:
        for p in range(q):
            u=B[p][q]*D[q]/D[p]
            for j in range(p+1):
                A[j][q]+=(-1)**(j+q)*C(p,j)*u
    return A,D

def check(k,a,direct=True):
    assert k>=2 and a>=SCALE*k**4
    ind=range(k+1)
    w,z=weights(k,a)
    delta=F(k**3,a)
    eps=F(k**2,a)
    for x in range(k):
        assert sum(w[p,r] for p,r in w if p<=x<r)==1
        assert abs(z[x,x+1]-1)<=min(2*delta,6*(k-x)*eps)
        if x:
            assert abs(z[x,x+1]-z[x-1,x])<=6*eps
    A,D=coefficients(k,a,w)
    H=[]
    for j in ind:
        def h(i):
            v=0
            for q in range(i+1):
                v+=A[j][q]*C(i,q)*F(C(a-j+i+q,q),C(a+q,q))
            return v
        H.append([h(i) for i in ind])
    assert H[k][k]==0
    for j in ind:
        for i in ind:
            if i==j:
                assert not H[j][i];continue
            assert H[j][i]<0
            if not j:assert -H[j][i]>=F(a,8*k)
            x,y=sorted([j,i])
            t=k-y;d=y-x;s=d//2
            W=F(fac(t+s),fac(t))
            scale=W/(y*a**s) if i<j else F(a**(d-s)*fac(t+s),y*fac(t+d))
            b=F(1) if d%2 else (F(1,y-1)+F(s*(2*s-1),t+s))/2
            assert H[j][i]/scale <= -b/4
            if d%2==0:
                assert b>=F(2*s,k)
                assert H[j][i]/scale <= -b+1250*s*delta
            else:assert H[j][i]/scale<=-F(1,2)
    if direct:
        # Invert the binomial transform to obtain a skew multiplier on
        # the unnormalized contraction matrix. Check it a second way
        # using only the original integer V in the proposed reduction.
        A[0][0]+=1;A[k][k]-=1
        M=[[ -sum(A[j][q]*((-1)**b*C(q,b))/D[q] for q in range(b,k+1))/(C(k,j)*C(k,b))
            for b in ind] for j in ind]
        L=lcm(*(v.denominator for row in M for v in row))
        Lm=[[int(m*L) for m in row] for row in M]
        for j in ind:
            for b in ind:assert Lm[j][b]==-Lm[b][j]
            for i in ind:
                terms=[(-1)**r*C(i,r)*C(a-j+i,r) for r in range(i+1)]
                def v(b):
                    return sum(terms[r]*C(k-i,b-r) for r in range(min(b,i)+1))
                lhs=L*((j==0)-(j==k and i==k))+sum(Lm[j][b]*v(b) for b in ind)
                assert lhs>=0 and lhs*C(k,j)==-L*H[j][i]
    print('PASS',k,a,'strict',k*(k+1),'direct',direct,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    args=list(map(int,sys.argv[1:])) or list(range(2,25))+[30,40,56]
    for k in args:
        for a in [SCALE*k**4,SCALE*k**4+17*k**3+1,10**20+k**6]:
            check(k,a)

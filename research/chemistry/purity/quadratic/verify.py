"""Reproduce exact signed contraction checks for the quadratic threshold.
Python 3.10 or later, standard library only. Run with assertions enabled.
"""
from fractions import Fraction as F
from math import comb as C, factorial as fac, lcm, prod
import sys

SCALE=2**26

def fall(x,n):
    return prod(range(x-n+1,x+1))

def diff(f,x,n):
    return sum((-1)**(n-i)*C(n,i)*f(x+i) for i in range(n+1))

def weights(k,a):
    g,w,A={},{},{}
    for r in range(1,k+1):
        t=k-r
        for p in range(r):
            d=r-p
            u=d//2
            g[p,r]=F(fac(t+u)*(4*(t+u+1)+u),fac(t)*r*a**u*4*(t+u+1)) if d%2 else F()
            w[p,r]=C(r,p)*sum((-1)**v*C(p,v)*g[p-v,r] for v in range(p+1))
    def phi(l,r):
        return C(r,l)*g[r-l,r] if l<=r<=k else F()
    for x in range(k):
        A[x]=1-sum(val for (p,r),val in w.items() if p<=x<r)
        assert A[x]==-sum(diff(lambda r:phi(l,r),x+1,l-1) for l in range(3,k+1,2))
        w[x,x+1]+=A[x]
        g[x,x+1]+=A[x]/(x+1)
        assert g[x,x+1]>0
    return w,g,A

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
    assert k>=2 and a>=SCALE*k**2
    ind=range(k+1)
    w,g,corr=weights(k,a)
    delta=F(k**2,a)
    for x in range(k):
        assert sum(w[p,r] for p,r in w if p<=x<r)==1
        assert abs(corr[x])<=64*delta
    A,D=coefficients(k,a,w)
    H=[]
    for j in ind:
        def h(i):
            return sum(A[j][q]*C(i,q)*F(C(a-j+i+q,q),C(a+q,q))for q in range(i+1))
        H.append([h(i) for i in ind])
    strict=0
    for j in ind:
        for i in ind:
            if i==j:
                assert not H[j][i]
                continue
            assert H[j][i]<=0
            strict+=H[j][i]<0
            x,y=sorted([j,i])
            t=k-y;d=y-x;s=d//2
            if j>i:
                # The exact lower-row formula from binomial inversion.
                val=sum(C(x,u)*g[u,y]*fall(a-d+u,u)*fall(d+x-u-1,x-u) for u in range(x+1))
                assert -H[j][i]==val/fall(a+x,x)
                assert (H[j][i]==0)==(x==0 and y%2==0)
            else:
                if x==0:assert -H[j][i]>=F(a,8*k)
                scale=F(a**(d-s)*fac(t+s),y*fac(t+d))
                b=F(1) if d%2 else F(1,y-1)+F(s*(2*s-1),t+s)
                assert (H[j][i]+int(x==0))/scale <= -b/(2 if d%2 else 4)
    assert strict==k*(k+1)-k//2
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
    print('PASS',k,a,'offdiagonal',k*(k+1),'strict',strict,'direct',direct,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    args=list(map(int,sys.argv[1:])) or list(range(2,25))+[30,40,56]
    for k in args:
        for a in [SCALE*k**2,SCALE*k**2+17*k**2+1,10**20+k**5]:
            check(k,a)

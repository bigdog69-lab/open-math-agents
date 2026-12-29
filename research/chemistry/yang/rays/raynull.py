"""Exact check of the approximate null vector and positivity margin on each chart."""
from functools import lru_cache
from fractions import Fraction as F
from flint import fmpz_poly
from raygram import *

def positive(flat,n):
    # Fraction-free symmetric elimination with strictly positive leading pivots.
    k=0
    C=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i,n):
            C[i][j]=int(flat[k])
            k+=1
    old=1
    for t in range(n):
        pivot=C[t][t]
        if pivot<=0:
            return False
        for i in range(t+1,n):
            for j in range(i,n):
                num=pivot*C[i][j]-C[t][i]*C[t][j]
                C[i][j],r=divmod(num,old)
                assert r==0
        old=pivot
    return True

@lru_cache(None)
def cheb_controls(d):
    # Integer-scaled Bernstein coefficients on [-1,1], indexed by row a.
    G=lcm(*(comb(d,i)for i in range(d+1)))
    B=[]
    for a in range(d+1):
        row=[]
        for k in range(d+1):
            z=sum((-1)**(k-j)*comb(2*k,2*j)*comb(d-k,a-j)
                  for j in range(max(0,a-d+k),min(a,k)+1))
            row.append(z*(G//comb(d,a)))
        B.append(row)
    return fmpz_mat(B)

def pos_chart(T,sizes,margin):
    # Each T[j] contains literal upper entries for the coefficient of Chebyshev T_j.
    assert T and all(ints(row)for row in T)
    width=sum(n*(n+1)//2 for n in sizes)
    assert all(len(row)==width for row in T)
    base=T[0].copy()
    i=0
    for n in sizes:
        for j in range(n):
            base[i]-=margin
            i+=n-j
    allC=(cheb_controls(len(T)-1)*fmpz_mat([base]+T[1:])).tolist()
    start=0
    total=0
    for n in sizes:
        k=n*(n+1)//2
        def step(C,depth):
            if all(positive(row,n) for row in C):
                return 1
            assert depth<12,"positivity unresolved"
            X=[fmpz_mat([row]) for row in C]
            A,B=halves(X)
            return (step([x.entries()for x in A],depth+1)+
                    step([x.entries()for x in B],depth+1))
        total+=step([r[start:start+k]for r in allC],0)
        start+=k
    return total

def cheb_product(m,d,index,count,i):
    # Substitute x=(2*index+1+v)/(2*count). Return the map multiplying
    # in the Chebyshev basis by 2^(m+1) (2*count)^m (1-x)^(m-i) x^i.
    y=2*index+1
    f=fmpz_poly([2*count-y,-1])**(m-i)*fmpz_poly([y,1])**i
    a=[0]*(m+1)
    for k,u in enumerate(f.coeffs()):
        for j in range(k+1):
            a[abs(k-2*j)]+=int(u)*comb(k,j)*2**(m-k)
    rows=[]
    for h in range(d+1):
        row=[0]*(m+d+1)
        for j,w in enumerate(a):
            row[abs(h-j)]+=w
            row[h+j]+=w
        rows.append(row)
    return fmpz_mat(rows)

def check_chart(A,D,level,bits,chart,sizes):
    index,count,r,T=chart
    assert ints([bits,index,count,r])
    assert 0<=index<count and 0<r<bits
    m,d=len(A)-1,len(T)-1
    pos_chart(T,sizes,1<<(bits-r))
    # Zero coefficient in the last column, which was appended for the rank proof.
    Q=fmpz_mat([row+[0]for row in T]).transpose()
    R=fmpz_mat(A[0].nrows(),d+m+1)
    for i,H in enumerate(A):
        R+=H*Q*cheb_product(m,d,index,count,i)
    den=D*(2*count)**m*2**(m+1+bits)
    num=sum(sum(abs(int(u))for u in row)**2 for row in R.tolist())
    # Residual smaller than gamma*margin/2. Correction in Frobenius norm
    # costs at most sqrt(2) times the norm in upper-triangular coordinates.
    assert (num<<(2*(level+r+1)))<den*den, (index,count,"residual too large")
    return F(index,count),F(index+1,count)

def proof_charts(A,D,cert):
    level,bits=cert['level'],cert['bits']
    end=F(0)
    for C in cert['charts']:
        left,right=check_chart(A,D,level,bits,C,cert['sz'])
        assert left==end
        print("Exact residual and positive weights:",left,"to",right,flush=True)
        end=right
    assert end==1

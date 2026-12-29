"""Certify a uniform right-inverse bound. Matrices are integer matrices.
A representational convention: A_i is the coefficient of (1-x)^(m-i) x^i,
with no binomial. The full polynomial is divided by the common D.
Only the Cholesky proposal uses a floating point routine. An integer
matrix identity with strict row diagonal dominance checks the proposal.
"""
from flint import fmpz_mat
from math import comb, lcm
import numpy as np
from itertools import combinations_with_replacement as upper

if not __debug__:
    raise RuntimeError("enable assertions")
def ints(v):
    return all(type(x) is int for x in v)

def polynomial(blocks,cert):
    anchor=cert['T']
    gamma=cert['level']
    sc=cert['sc']
    aug=cert['aug']
    assert type(anchor) is int and anchor>=1
    assert type(gamma) is int and 1<=gamma<27
    assert type(sc) is list and ints(sc)
    assert type(aug) is list and ints(aug)
    # A block stores its order, diagonal degrees and matrices with
    # row-major upper triangle in the rows and orbit coordinates in the columns.
    order=[r for r,deg,coef in blocks]
    assert order==cert['sz'] and sum(order)==len(sc)
    n=len(aug)
    w=sum(r*(r+1)//2 for r in order)
    m=max(max(deg) for r,deg,coef in blocks)
    shift=max(6,-2*min(sc))
    D=2**shift*anchor**m
    A=[fmpz_mat(w+1,n) for _ in range(m+1)]
    a=b=0
    for r,deg,coef in blocks:
        assert len(deg)==r and ints(deg) and min(deg)>=0
        assert all(Q.ncols()==n and Q.nrows()==r*(r+1)//2 for Q in coef)
        mat=[Q.tolist() for Q in coef]
        for row,(i,j) in enumerate(upper(range(r),2)):
            d,rem=divmod(deg[i]+deg[j],2)
            assert rem==0
            assert all(not any(c[row])for c in mat[d+1:])
            # t=d_ambient-34=anchor*(1-x)/x. Divide by (t+anchor)^d.
            scale=(1+(i!=j))*2**(sc[b+i]+sc[b+j]+shift)
            nz=[[z for z,v in enumerate(c[row]) if v]for c in mat[:d+1]]
            for h in range(m+1):
                loc=range(max(0,d-h),min(m-h,d,len(mat)-1)+1)
                target=A[h]
                vals=[0]*n
                for k in loc:
                    u=scale*comb(m-d,h-d+k)*anchor**(m-d+k)
                    for z in nz[k]:
                        vals[z]+=u*int(mat[k][row][z])
                for z,num in enumerate(vals):
                    if num:target[a,z]=num
            a+=1
        b+=r
    assert a==w
    for i,X in enumerate(A):
        for j,v in enumerate(aug):
            X[w,j]=v*comb(m,i)*(D//64)
    return [Z.transpose() for Z in A],D,w

def rounded_gram(A,D,gamma):
    # Replace each Bernstein control by a matrix on a dyadic grid.
    # The uniform error is at most sqrt(n r)/scale <= 2^(-gamma)/8.
    m=len(A)-1
    n,r=A[0].nrows(),A[0].ncols()
    scale=1<<29
    assert n*r*(8<<gamma)**2<scale**2
    W=[]
    for i,X in enumerate(A):
        c=comb(m,i)
        B=D*c
        vals=[(int(u)*scale//B)*c for u in X.entries()]
        W.append(fmpz_mat(n,r,vals))
    R=[fmpz_mat(n,n) for _ in range(2*m+1)]
    for i,B in enumerate(W):
        for j in range(i,m+1):
            v=B*W[j].transpose()
            R[i+j]+=v if i==j else v+v.transpose()
    del W
    # Elevate to a common denominator on the Bernstein controls of G.
    L=lcm(*(comb(2*m,i)for i in range(2*m+1)))
    return [g*(L//comb(2*m,i))for i,g in enumerate(R)],L*scale**2

def halves(C):
    # With denominator multiplied by 2^k for degree k.
    k=len(C)-1
    A=[];B=[]
    while C:
        c=1<<(len(C)-1)
        A.append(C[0]*c);B.append(C[-1]*c)
        C=[x+y for x,y in zip(C,C[1:])]
    return A,B[::-1]

def pos_control(G,D,level):
    # Test G/D - (9*gamma/8)^2 I >= 0, where gamma=2^-level.
    # First try a Cholesky factor at a larger subtraction.
    n=G.nrows()
    assert G.ncols()==n
    Z=G.tolist()
    try:
        R=np.array(Z,dtype=float)/float(D)
        R[np.diag_indices(n)]-=(1.5*2.**(-level))**2
        H=np.linalg.cholesky(R)
    except np.linalg.LinAlgError:
        return False
    L=1<<55
    X=fmpz_mat(n,n,[round(float(v)*L)for v in H.flat])
    Q=(G*(L*L)-X*X.transpose()*D)
    shift=(9*L//(8<<level))**2*D
    for i,row in enumerate(Q.tolist()):
        if 2*int(row[i])<=shift+sum(abs(int(v))for v in row):
            return False
    return True

def gram_proof(A,D,level):
    G,U=rounded_gram(A,D,level)
    m=len(G)-1
    print("Gram bound: checking",m+1,"Bernstein coefficients before subdivision",flush=True)
    def step(B,u,d):
        # Visit centralized controls first, so failed parent intervals are cheap.
        order=sorted(range(m+1),key=lambda i:abs(m-2*i))
        if all(pos_control(B[i],u,level) for i in order):
            B.clear()
            print("  passed at subdivision depth",d,flush=True)
            return 1
        assert d<10,"could not certify Gram lower bound"
        P,Q=halves(B)
        B.clear()
        return step(P,u<<m,d+1)+step(Q,u<<m,d+1)
    n=step(G,U,0)
    print("Gram lower bound passed on",n,"intervals, singular value >= 2^-"+str(level),flush=True)
    return n

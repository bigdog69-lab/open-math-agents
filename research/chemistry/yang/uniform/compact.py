"""Reduced-memory Gram check for the higher particle counts.

The mathematical test is the same as in ../rays/raygram.py. We use a
finer grid, release the input matrices after rounding, keep only the
upper triangles, and subdivide an identity matrix of Bernstein weights.
Only one full symmetric control is needed for the positivity test.
"""
from pathlib import Path
from math import comb,lcm
from itertools import combinations_with_replacement as upper
import gc,gzip,json,sys
import numpy as np
from verify import (raygram,Moment,checked_blocks,dimension_checks,fmpz_mat)

if not __debug__:
    raise RuntimeError("enable assertions")

def compact_gram(A,D,level,scale=1<<32):
    # Consumes A. A[i]/(D*binom(m,i)) is an input Bernstein control.
    assert type(scale) is int and scale>0
    m=len(A)-1
    n,r=A[0].nrows(),A[0].ncols()
    assert n*r*(8<<level)**2<scale**2
    W=[]
    for i in range(m+1):
        X=A[i]
        assert X.nrows()==n and X.ncols()==r
        c=comb(m,i)
        den=D*c
        W.append(fmpz_mat(n,r,[(int(x)*scale//den)*c for x in X.entries()]))
        A[i]=None
        del X
    A.clear()
    gc.collect()
    # Each output is the upper triangle of a symmetric n-by-n
    # Bernstein control for W(x)W(x)^T with one common denominator.
    L=lcm(*(comb(2*m,k)for k in range(2*m+1)))
    packed=[]
    for k in range(2*m+1):
        H=fmpz_mat(n,n)
        for i in range(max(0,k-m),(k+1)//2):
            H+=W[i]*W[k-i].transpose()
        H+=H.transpose()
        if k%2==0:
            H+=W[k//2]*W[k//2].transpose()
        K=H*(L//comb(2*m,k))
        U=fmpz_mat(1,n*(n+1)//2,[K[i,j] for i,j in upper(range(n),2)])
        packed.append(U)
        del H,K,U
    return packed,L*scale**2,n

def control(G,row,n):
    # De Casteljau on the unit vectors produces nonnegative integer
    # weights. Scaling is tracked separately by the caller.
    assert row.nrows()==1 and row.ncols()==len(G)
    out=fmpz_mat(1,n*(n+1)//2)
    for v,g in zip(row.entries(),G):
        if v:out+=g*v
    Q=fmpz_mat(n,n)
    for (i,j),v in zip(upper(range(n),2),out.entries()):
        Q[i,j]=Q[j,i]=v
    return Q

def positive(G,D,level):
    # A successful test certifies G/D > (9*gamma/8)^2 I. The floating
    # factorization and refinements only generate candidate integers X.
    n=G.nrows()
    assert n==G.ncols() and D>0 and type(level) is int and 0<=level<=60
    diag=max(1,max(int(G[i,i])for i in range(n))//D)
    s=diag.bit_length()//2+n.bit_length()+2*level+6
    L=1<<max(55,s)
    U=D*L*L
    shift=(9*L//(8<<level))**2*D
    # A larger diagonal shift leaves slack for the final Gershgorin test.
    # If close to the boundary, test a smaller shift before subdividing.
    A=np.array(G.tolist(),dtype=float)/float(D)
    for r in (12,10):
        R=A.copy()
        R[np.diag_indices(n)]-=(r*2.**(-level-3))**2
        t=(r*L//(8<<level))**2*D
        try:H=np.linalg.cholesky(R)
        except np.linalg.LinAlgError:continue
        X=fmpz_mat(n,n,[round(float(v)*L) for v in H.flat])
        for it in range(4):
            E=G*(L*L)-X*X.transpose()*D
            rows=E.tolist()
            if all(2*int(row[j])>shift+sum(abs(int(v))for v in row)
                   for j,row in enumerate(rows)):
                return True
            if it==3:break
            # X/L = H to working precision. For the exact residual E,
            # solve H V^t + V H^t = (E - t I) / U approximately.
            for j,row in enumerate(rows):row[j]-=t
            Z=np.array(rows,dtype=float)/float(U)
            try:B=np.linalg.solve(H,np.linalg.solve(H,Z).T)
            except np.linalg.LinAlgError:break
            T=np.tril(B)
            T[np.diag_indices(n)]*=.5
            V=H@T
            if not np.all(np.isfinite(V)):break
            X+=fmpz_mat(n,n,[round(float(v)*L)for v in V.flat])
            H+=V
    return False

def proof(A,D,level):
    G,U,n=compact_gram(A,D,level)
    k=len(G)-1
    print("Gram bound: checking",k+1,"Bernstein coefficients before subdivision",flush=True)
    order=sorted(range(k+1),key=lambda i:abs(k-2*i))
    def step(B,u,d):
        if all(positive(control(G,B[i],n),u,level)for i in order):
            print("  passed at subdivision depth",d,flush=True)
            return 1
        assert d<10,"could not certify Gram lower bound"
        L,R=raygram.halves(B)
        return step(L,u<<k,d+1)+step(R,u<<k,d+1)
    start=[fmpz_mat(1,k+1,[int(i==j) for j in range(k+1)]) for i in range(k+1)]
    count=step(start,U,0)
    print("Gram lower bound passed on",count,"intervals, singular value >= 2^-"+str(level),flush=True)
    return count

def verify(path):
    cert=json.loads(gzip.decompress(path.read_bytes()))
    p,q=cert['p'],cert['q']
    d0,base=cert['minimum'],cert['sample']
    assert raygram.ints([p,q,d0,base]) and min(p,q)>=3 and p%2==q%2==1
    assert d0%2==base%2==0 and p+q<=d0<=base and 2*p+q<=base
    assert path.name==f'{p}-{q}.json.gz'
    print("Checking",path.name,flush=True)
    a=Moment(p,q,d0)
    blocks=checked_blocks(a,cert)
    A,D,w=raygram.polynomial(blocks,cert)
    del blocks
    gc.collect()
    print("Map width",w,"plus 1. Degree",len(A)-1,flush=True)
    dimension_checks(A,D,cert)
    proof(A,D,cert['level'])
    print("PASS",p,q,"at every even dimension >=",d0,flush=True)

if __name__=='__main__':
    if len(sys.argv)<2:raise SystemExit("provide one or more *.json.gz files")
    for file in sys.argv[1:]:
        verify(Path(file))
        gc.collect()

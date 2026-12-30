"""Integer Gram test with an optional local C++ accelerator.

Build liblower.so from lower.cpp in this directory before running.
The proof uses the same rounded Gram polynomial as compact.py. Each
symmetric control is truncated to 80 fractional bits. The entrywise
errors from this truncation, repeated bisection and the last dot product
are included in the test in lower.cpp. Errors of floating-point
proposals need no bound. They affect the chance of a successful check.
"""
import ctypes as ct
import sys,gc
from pathlib import Path
import numpy as np
from scipy.linalg import solve_triangular
import compact
from verify import raygram, Moment, checked_blocks, dimension_checks
import json,gzip

if not __debug__ or sys.byteorder!='little':
    raise RuntimeError("requires enabled assertions and little endian integers")

lib=ct.CDLL(str(Path(__file__).resolve().with_name('liblower.so')))
def declare(f,ints,ptrs):
    f.restype=ct.c_int
    f.argtypes=[ct.c_int]*ints+[ct.c_void_p]*ptrs
    return f
halve=declare(lib.halve,2,2)
matrix=declare(lib.matrix,1,2)
certify=declare(lib.certify,5,4)
direct=declare(lib.direct,4,1)

def fixed(G,U,n):
    assert 1<=n<=2048 and 2<=len(G)<=97 and U>0
    U=int(U)
    p=n*(n+1)//2
    Q=np.empty((len(G),p,16),dtype=np.uint8)
    for i,row in enumerate(G):
        assert row.nrows()==1 and row.ncols()==p
        # Signed little-endian 128-bit integers. The conversion either
        # represents the rounded value exactly or raises OverflowError.
        v=b''.join(((int(x)<<80)//U).to_bytes(16,'little',signed=True)
                   for x in row.entries())
        Q[i].reshape(-1)[:]=np.frombuffer(v,dtype=np.uint8)
        G[i]=None
    G.clear()
    return Q

def check(C,n,k,depth,level):
    assert C.shape==(n*(n+1)//2,16) and C.dtype==np.uint8 and C.flags.c_contiguous
    assert all(type(i) is int for i in (n,k,depth,level))
    assert 1<=n<=2048 and 1<=k<=96 and 0<=depth<=12 and 0<=level<=36
    A=np.empty((n,n),dtype=np.float64)
    E=np.empty_like(A)
    c=C.ctypes.data
    result=direct(n,level,k,depth,c)
    if result==1:return True
    assert result==0
    assert matrix(n,c,A.ctypes.data)==0
    for r in (12,10):
        R=A.copy()
        R[np.diag_indices(n)]-=(r*2.**(-level-3))**2
        try:H=np.linalg.cholesky(R)
        except np.linalg.LinAlgError:continue
        a=np.zeros((n,n),dtype=np.int64)
        b=np.zeros_like(a)
        V=H
        for it in range(4):
            scaled=V*2.**14
            if not (np.max(np.abs(scaled))<2.**30):break
            top=np.trunc(scaled)
            a+=top.astype(np.int64)
            b+=np.rint((scaled-top)*2.**52).astype(np.int64)
            carry=b//(1<<52)
            a+=carry
            b-=carry*(1<<52)
            result=certify(n,level,k,depth,r,c,a.ctypes.data,b.ctypes.data,E.ctypes.data)
            if result==1:return True
            assert result==0,result
            if it>=3:break
            try:
                X=solve_triangular(H,E,lower=True,check_finite=False)
                B=solve_triangular(H,X.T,lower=True,check_finite=False)
            except np.linalg.LinAlgError:break
            T=np.tril(B)
            T[np.diag_indices(n)]*=.5
            V=H@T
            H+=V
            del X,B,T
    return False

def check_tree(Q,n,level):
    k=len(Q)-1
    p=n*(n+1)//2
    assert 1<=n<=2048 and 1<=k<=96 and 0<=level<=36
    assert Q.shape==(k+1,p,16) and Q.dtype==np.uint8 and Q.flags.c_contiguous
    order=sorted(range(k+1),key=lambda i:abs(2*i-k))
    def step(B,d,first):
        if all(check(B[i],n,k,d,level) for i in order):
            print("  passed interval",first,"at subdivision depth",d,flush=True)
            return 1
        assert d<12,"could not certify Gram lower bound"
        R=np.empty_like(B)
        assert halve(k,p,B.ctypes.data,R.ctypes.data)==0
        count=step(B,d+1,first*2)
        return count+step(R,d+1,first*2+1)
    return step(Q,0,0)

def proof(A,D,level):
    # Use the original 29-bit grid whenever its norm estimate suffices.
    nr=A[0].nrows()*A[0].ncols()
    exponent=29 if nr*(8<<level)**2 < (1<<58) else 32
    G,U,n=compact.compact_gram(A,D,level,1<<exponent)
    print('Grid exponent',exponent,flush=True)
    print("Compressed Gram. Checking",len(G),"controls at dimension",n,flush=True)
    Q=fixed(G,U,n)
    gc.collect()
    count=check_tree(Q,n,level)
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

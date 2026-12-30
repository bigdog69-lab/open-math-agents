"""Second check via subset counts and polynomial multiplication.
Python 3.10+, python-flint. The main check needs only the standard library.
"""
import sys, math, itertools, json, gzip
from collections import defaultdict
from math import comb, isqrt
from flint import fmpz_mat, fmpz_poly

if not __debug__:
    raise RuntimeError("assertions required")

def index(M):
    n = sum(M[0])
    out = []
    for D in (M, list(zip(*M))):
        for p in itertools.permutations(range(3)):
            U = [tuple(row[c] for c in p) for row in D]
            if n%2 and len(set(U))<3:
                return (),0
            # only the sorted row order can give the least table
            changes = sum(p[i]>p[j] for i,j in itertools.combinations(range(3),2))
            changes += sum(U[i]>U[j] for i,j in itertools.combinations(range(3),2))
            out.append((tuple(sorted(U)),(-1)**(n*changes)))
    M,s = min(out)
    return ((),0) if (M,-s) in out else (M,s)

def rotation(B,q,w,j,scale):
    # A forced crossing contributes -1, a retained member of the
    # intersection contributes X. The other w-j members are unconstrained.
    P = fmpz_poly([-1,1])**j
    Q = fmpz_poly([comb(q-j,i)*comb(B-q-j,w-j-i)
                   for i in range(q-j+1)])
    Z = P*Q
    assert Z.degree() == q
    d = comb(B,j)-(comb(B,j-1) if j else 0)
    a = d*comb(B-2*j,q-j)
    b = comb(B,q)*comb(B-2*j,w-j)
    for u in range(q+1):
        t = comb(q,u)*comb(B-q,w-u)
        z = int(Z[u])
        # Compute the norm via the dimension of the degree-j space.
        v = isqrt(a*(z*scale)**2//(t*b))
        yield -v if z<0 else v

def check(rec):
    k = rec['k']
    n,S,mu = rec["n"],rec['scale'],rec['margin']
    assert type(n) is int and type(k) is int and 2<=k<=n//2
    V = rec['coefficients']
    assert mu>0 and S>0 and 16*rec['stability']>=S
    assert all(type(x) is int for x in V)
    offset = 0
    total = defaultdict(int)
    err = 0
    P = S
    for t in range(n+1):
        m,B = n-t,2*n-t
        labels = sorted({min(r,t-r) for r in (0,1,k) if r<=t})
        R = {a:m+a for a in labels}
        tr = {(x,z):[0]*(R[x]+1) for x in labels for z in labels if x<=z}
        for j in range(max(R.values())+1):
            sel = [x for x in labels if j<=R[x] and
                   (x!=t-x or j%2==n%2)]
            terms = sel[1:] if j==m else sel
            a = len(terms)
            if not a:
                continue
            H = fmpz_mat(a,a)
            for b in range(a):
                for e in range(b+1):
                    H[b,e] = H[e,b] = V[offset]
                    offset += 1
            for s in range(1,a+1):
                A = fmpz_mat([[H[c,b]-(mu if b==c else 0)
                               for c in range(s)] for b in range(s)])
                assert A.det()>0
            if j==m:
                U = fmpz_mat([[-1]+[int(i==h) for h in range(a)]
                              for i in range(a)])
                H = U.transpose()*H*U
            for r,x in enumerate(sel):
                for c,z in enumerate(sel):
                    if x>z:
                        continue
                    y = int(H[r,c])*(1 if x==z else 2)
                    if not y:
                        continue
                    for u,value in enumerate(rotation(B,R[x],R[z],j,S)):
                        tr[x,z][u] += y*value
                    err += (R[x]+1)*abs(y)
        for (x,z),row in tr.items():
            if x==0:
                P = min(P,list(rotation(B,m,R[z],m,S))[-1])
            for u,value in enumerate(row):
                M = [[t-z-x+u,R[z]-u,x],[R[x]-u,u,t-x],[z,t-z,m]]
                assert all(sum(row)==n and min(row)>=0 for row in M)
                assert all(sum(row)==n for row in zip(*M))
                swaps = sum(M[i][b]*M[j][a] for (i,j),(a,b) in
                            itertools.product(itertools.combinations(range(3),2),repeat=2))
                sign = (-1)**((swaps+M[0][1]*M[1][0]+(x-z)*m)%2)
                a0,s0 = index(M)
                total[a0] += s0*value*sign
    assert offset==len(V)
    def simple(i):
        return index([[n,0,0],[0,n-i,i],[0,i,n-i]])
    del total[simple(0)[0]]
    total[simple(1)[0]] += simple(1)[1]*rec['stability']*S
    total[simple(k)[0]] += simple(k)[1]*(-1)**k * S*S
    assert P>0
    rep = (S+P-1)//P
    loss = err+sum(abs(y) for y in total.values())
    assert (rep+1)**3*4*loss < mu*S
    print('PASS',n,k,'pivot',rep,'error numerator',loss,flush=True)
    return n,k

if __name__=='__main__':
    done=set()
    for path in sys.argv[1:]:
        for rec in json.load(gzip.open(path)):
            k=check(rec)
            assert k not in done
            done.add(k)
    assert done

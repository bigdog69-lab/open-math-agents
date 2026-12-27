"""Finite checks for the sublinear-bound manuscript. Python 3.10+, no packages.
These calculations exercise the normalization and determinant identities.
They cannot prove the asymptotic claim.
"""
from itertools import combinations
from fractions import Fraction

def require(ok,why):
    if not ok:
        raise ValueError(why)

def det(a):
    """Bareiss elimination on integers, including pivoting."""
    n = len(a)
    b = [list(row) for row in a]
    sign,prev = 1,1
    for j in range(n-1):
        i = next((i for i in range(j,n) if b[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            b[i],b[j] = b[j],b[i]
            sign = -sign
        pivot = b[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                q,r = divmod(pivot*b[i][k]-b[i][j]*b[j][k],prev)
                require(r==0,'inexact elimination')
                b[i][k] = q
        prev = pivot
    return sign*b[-1][-1] if n else 1

def sub(a,s):
    return [[a[i][j] for j in s] for i in s]

def plus(a,t):
    return [[e+t for e in row] for row in a]

def coeff(a):
    # Descending coefficients of det(zI+A), or ascending of det(I+zA).
    n = len(a)
    return [sum(det(sub(a,s)) for s in combinations(range(n),j))
            for j in range(n+1)]

def stable(a):
    # For a monic polynomial, positivity of every leading principal
    # minor of the Hurwitz matrix is equivalent to left-half-plane roots.
    b = coeff(a)
    n = len(a)
    def val(j):
        return b[j] if 0<=j<=n else 0
    return all(det([[val(2*j+1-i) for j in range(k)] for i in range(k)])>0
               for k in range(1,n+1))

def cramer(a):
    return [det([[1 if j==k else x for j,x in enumerate(row)] for row in a])
            for k in range(len(a))]

def positive(a):
    d = det(a)
    return d!=0 and all(q*d>0 for q in cramer(a))

def nondegenerate(a):
    for k in range(1,len(a)+1):
        for s in combinations(range(len(a)),k):
            b = sub(a,s)
            if not det(b) or not all(cramer(b)):
                return False
    return True

def matrix(M):
    # Values from the ray in Geneson's Theorem 3.2, equation (19).
    # Scale I-W by 25000 at ε=1/1000 and δ=(29/25)ε.
    return [[25*(i==j)+54*x+24975 for j,x in enumerate(row)]
            for i,row in enumerate(M)]

def pencil(M):
    n = len(M)
    active = [i for i,row in enumerate(M) if any(row)]
    for j in set(range(n))-set(active):
        if any(row[j] for row in M):
            return False
    B = sub(M,active)
    h = len(B)
    f = coeff(B)+[0]*(n-h+1)
    f1 = coeff(plus(B,1))+[0]*(n-h+1)
    # Rank-one derivative on h active vertices plus n-h isolated vertices.
    g = [f1[k]-f[k]+((n-h)*f[k-1] if k else 0) for k in range(n+2)]
    for t in [2,7]:
        require(coeff(plus(M,t))+[0]==[x+t*y for x,y in zip(f,g,strict=True)],
                'pencil or isolated-vertex identity failed')
    return True

def small():
    total = condensed = supported = exceptional = 0
    for n in [2,3,4]:
        for mask in range(1<<(n*(n-1))):
            bits = iter((mask>>j)&1 for j in range(n*(n-1)))
            M = [[next(bits) if i!=j else 0 for j in range(n)] for i in range(n)]
            total+=1
            ok = pencil(M)
            condensed+=int(ok)
            a = matrix(M)
            if positive(a):
                require(ok,'positive support with a zero row and nonzero column')
                supported+=1
                if mask and stable(a):
                    exceptional+=1
    print(total,'missing-edge matrices,',condensed,'pencil checks,',
          supported,'positive fixed points,',exceptional,'stable full-support noncliques.')
    require(total==4164 and exceptional==0,'unexpected small-network results')

def six():
    M = [[0,0,0,0,1,1], [0,0,0,0,0,1], [0,0,0,0,0,1],
         [1,1,0,0,1,0], [0,0,1,1,0,0], [0,0,0,1,1,0]]
    eps = Fraction(1,1000)
    delta = eps*Fraction(29,25)
    q = delta*(1-eps)/eps
    require(eps<delta/(1+delta) and q>1,'parameters')
    r,t = eps/(eps+delta),(1-eps)/(eps+delta)
    require((1-r)*t/(r*(r+t))==q,'ratio')
    a = matrix(M)
    require(det([[25*(i==j)+54*x for j,x in enumerate(row)] for i,row in enumerate(M)])
            ==4482473725,'check transcription of equation (19)')
    require(pencil(M) and positive(a) and nondegenerate(a) and stable(a),
            "Geneson's six-vertex example")
    print('Six-vertex positive control passed at q =',q)

if __name__=='__main__':
    small()
    six()

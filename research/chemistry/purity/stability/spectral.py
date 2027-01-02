"""Small examples for the fixed-order transfer, spectral weights and averaging.

Requires car.py and split.py. Integer masks and exact fractions, no packages.
The last example directly accumulates a contraction on all 4960 determinants
in a pairing state with one additional occupied mode.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial
from random import Random

from car import bits, cross, sign
from split import Z, add, block, check, gram, inner, norm, random_form


def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0


def pair(x,y):
    return {(i,j): z*u for i,z in x.items() for j,u in y.items()}


def move(x,mask):
    # Ordinary two-copy transfer from second to first.
    out = {}
    for (i,j),v in x.items():
        for bit in bits(j & ~i & mask):
            add(out, (i|bit,j^bit), v*(cross(bit,i)*cross(bit,j)))
    return out


def change(x,d,n):
    # The new vacuum is the filled first n orbitals. Put outside particles
    # before holes in the order of the new exterior coordinates.
    y = {}
    E = 2**n-1
    for i,z in x.items():
        h, p = E & ~i, i & ~E
        a = E
        e = 1
        for j in list(bits(h))[::-1] + list(bits(p))[::-1]:
            e *= cross(j,a)
            a ^= j
        check(a,i,'change of vacuum')
        add(y, (p >> n) | (h << (d-n)), z*e)
    return y


def sectors(x,d,n):
    E = 2**n-1
    P = 2**d-1-E
    parts = defaultdict(dict)
    for i,z in x.items():
        parts[(i & P).bit_count()][i] = z
    g = {}
    for u,v in parts.items():
        y = change(v,d,n)
        for a in range(u+1):
            for b in range(u+1):
                entries = {ij:w for ij,w in block(y,a+b).items()
                           if (ij[0] >> (d-n)).bit_count()==b}
                g[u,a,b] = gram(entries)
    count = 0
    for u,xx in parts.items():
        for v,yy in parts.items():
            z = pair(xx,yy)
            for a in range(v+1):
                w = z
                for b in range(u+1):
                    left = F(norm(w),(factorial(a)*factorial(b))**2)
                    val = Z()
                    for j in range(min(u,v,a)+1):
                        for l in range(min(u,v,b)+1):
                            fac = sign(j+l)*choose(v-j,a-j)*choose(u-l,b-l)
                            val += inner(g[u,j,l], g[v,j,l])*fac
                    check(val,Z(left),('sector formula',d,n,u,v,a,b))
                    count += 1
                    w = move(w,E)
                z = move(z,P)
    return count


def R(n,r,i):
    return F(sum(sign(j)*comb(i,j)**2*choose(n-i,r-j)
                 for j in range(i+1)),comb(n,r))


def spectral(x,d,n):
    f = [F(norm(gram(block(x,r))),comb(n,r)*norm(x)**2) for r in range(n+1)]
    xx = pair(x,x)
    B = []
    for r in range(n+1):
        b = F(norm(xx),norm(x)**2*comb(n,r)*factorial(r)**2)
        check(b,sum(sign(j)*comb(r,j)*f[j] for j in range(r+1)),'transfer moment')
        B.append(b)
        xx = move(xx,2**d-1)
    # Recover the transfer weights from the triangular system.
    pi = [F(0)]*(n+1)
    def U(i,r):
        return F(choose(i,r)*comb(i+r,r),comb(n,r))
    for r in reversed(range(n+1)):
        pi[r] = (B[r]-sum(pi[i]*U(i,r) for i in range(r+1,n+1))) / U(r,r)
    if min(pi)<0:
        raise ValueError('negative spectral weight',pi)
    check(sum(pi),1,'total weight')
    for h in (0,1,2,4,n,2*n):
        left = [F((h+1)*comb(n,j),(h+n+1)*comb(h+n,j)) for j in range(n+1)]
        right = [F(comb(h,i),comb(h+1+i,i)) for i in range(n+1)]
        check(sum(a*b for a,b in zip(left,f)), sum(a*b for a,b in zip(right,pi)),
              'beta multipliers')
    for s in (0,1,6,9):
        N = n+s
        for l in range(N+1):
            p = [F(comb(n,j)*choose(s,l-j),comb(N,l)) for j in range(n+1)]
            check(sum(p),1,'uniform subset law')
            check(sum(a*b for a,b in zip(p,f)),sum(pi[i]*R(N,l,i) for i in range(n+1)),
                  'Bernstein degree elevation')
            alt = sum(sign(j)*p[j] for j in range(n+1))
            if abs(alt)>2*max(p):
                raise ValueError('parity bound')
    return max(pi)


def example():
    # One fixed orbital and three pairs drawn from 32. Each original
    # determinant, and each summand of the tested three-form, has weight one.
    q = 32
    masks = [3 << (2*i+1) for i in range(q)]
    counts = [0]*(1+2*q)
    out = {}
    for triple in combinations(masks,3):
        v = 1+sum(triple)
        for b in bits(v):
            counts[b.bit_length()-1] += 1
        for b in triple:
            t = b|1
            out[v^t] = out.get(v^t,0)+cross(t,v^t)
    m = comb(q,3)
    f1 = F(sum(x*x for x in counts),7*m*m)
    lam = F(sum(x*x for x in out.values()),q*m)
    f3_bound = lam**2/comb(7,3)
    check((f1,lam,f3_bound), (F(25,112), F(45,16), F(405,1792)),'finite example')
    print(f'{m} determinants: f1 = {f1}, quotient = {lam}, f3 >= {f3_bound} > f1. PASS')


if __name__ == '__main__':
    rng = Random(107)
    pairs = 0
    cases = [(4,2),(5,2),(5,3),(6,4),(7,3),(7,4),(8,5)]
    for d,n in cases:
        x = random_form(rng,d,n)
        pairs += sectors(x,d,n)
        spectral(x,d,n)
    print(f'{pairs} particle and hole sector identities in {len(cases)} states. PASS')
    print('Divided powers, transfer law, beta multipliers, degree elevation and parity. PASS')
    example()

"""Independent checks of the expansion against the unexpanded lines of the paper.
Read verify.py and this file in the same directory. Use python3 -B crosscheck.py.
"""
from math import comb, factorial, prod
from fractions import Fraction as F
import sys
from verify import weights, coefficients, fall, diff, SCALE

def check(k, a):
    w, g, adj = weights(k, a)
    J, D = coefficients(k, a, w)
    delta = F(k**3, a)
    count = 0
    for x in range(k):
        for y in range(x+1, k+1):
            d, t = y-x, k-y
            s, width = d//2, (d+1)//2
            A = t+s
            scale = F(a**width*factorial(A), y*factorial(t+d))
            b = F(1) if d%2 else F(1, y-1)+F(s*(2*s-1), A)
            C = comb(y, x)
            def U(q):
                return F(comb(a+d+q, q), comb(a+q, q))
            def phi(l, r):
                return comb(r, l)*g[r-l, r] if l<=r<=k else F()
            def ij(product):
                v = sum(w[p,x]*(C*product(x)-F(comb(y,p),comb(x,p))*product(p))
                        for p in range(x))
                v += sum(w[p,r]*(-1)**(p-x)*comb(p,x)*F(r-p,r-x)
                         *comb(y,p)*product(p)
                         for p in range(x+1, y+1) for r in range(p+1,k+1))
                return v
            u = ij(lambda q:1)
            assert (F(u)+(x==0))/C == (-1)**d*sum(
                F(l,l+d)*diff(lambda r:phi(l,r), x, d+l) for l in range(1,k+1))
            first = ij(U)
            if d%2:
                assert abs(first)/scale <= 5*delta
            else:
                assert first/scale <= 38*b*delta**2
                assert abs(first-u)/scale <= 4*b*delta**2
            hxy = sum(J[x][q]*comb(y,q)*U(q) for q in range(y+1))
            plain, corrected, extra = {}, F(), F()
            for alpha in range(d):
                q = y-alpha
                for beta in range(d-alpha):
                    p = x+beta
                    Z = prod((F(a+z,a) for z in range(p+1,q+1)), start=F(1))
                    for gamma in range(k-q+1):
                        r = q+gamma
                        for v in range(p+1):
                            if (r-p+v)%2==0:
                                continue
                            N = alpha+beta+gamma+v
                            h = N//2
                            M = beta+gamma-h
                            order = (r-p+v-1)//2
                            assert A-M == k-r+order
                            assert h == width+order-(q-p)
                            B = F(y,q)*fall(y,alpha)*fall(p,beta)*fall(r-1,gamma)*fall(p,v)
                            R = F(factorial(A-M),factorial(A))*fall(t+d,beta)*fall(t+alpha,gamma)
                            z = (B*R*(-1)**(d+alpha+v)
                                 / prod(factorial(z) for z in (alpha,beta,gamma,v)) / a**h)
                            plain[h] = plain.get(h,F()) + z
                            corrected += z*U(q)*Z
                            if r-p+v==1:
                                extra += adj[p]*z*U(q)*Z
                            count += 1
            assert hxy == first + scale*(corrected+extra)
            assert plain[0] == -b
            if d%2:
                assert abs(extra) <= delta
            else:
                assert abs(extra) <= 5*b*delta
                assert abs(corrected-sum(plain.values())) <= 18*b*delta
                for h in range(1,6):
                    assert abs(plain.get(h,0)) <= b*delta**h
                assert sum(abs(v) for h,v in plain.items() if h>=6) <= F(14,1000)*b
            assert hxy/scale <= -b/2
    print('PASS', k, a, 'upper pairs', k*(k+1)//2, 'summands', count, flush=True)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    for k in range(2,13):
        for a in [SCALE*k**3, SCALE*k**3+1+k**4]:
            check(k, a)

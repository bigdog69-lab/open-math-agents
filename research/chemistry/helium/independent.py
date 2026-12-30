"""Direct polynomial verification with python-flint. No sampling or fitting.

X=2/Z, 0<=X<=1. Coefficients are formed in Q[X].
All radial functions have exponents in integer multiples of 1/8.
"""
from flint import fmpq as Q, fmpq_poly as P
from functools import lru_cache
from math import factorial, comb
from pathlib import Path
import hashlib

if not __debug__:
    raise SystemExit("Assertions required.")

C=[
    [0,0,0,1000000000,0,0,0,0,0,0],
    [2685084,-38138314,197462351,946175795,-536048651,431684704,-130401017,121431148,-52048489,2334618],
    [2571410,-42428684,433198251,447886311,-277522261,329726541,-37996767,71723946,-34539529,-757292],
    [-3030308,97037046,399240472,32253255,198787361,16419603,137545315,-41964074,9803608,-5822390],]
X=P([0,1])
one=P([1])
t=X/2
# Lagrange interpolation on 0,1/3,2/3,1 in X.
v=3*X
basis=[-(v-1)*(v-2)*(v-3)/6,v*(v-2)*(v-3)/2,-v*(v-1)*(v-3)/2,v*(v-1)*(v-2)/6]

class Rad:
    """Finite sums of c(X) exp(-k r/8) r^j. Coefficients are polynomials."""
    def __init__(self,data):
        self.data={k:P(z) if isinstance(z,(int,Q)) else z for k,z in data.items() if z}
    def __add__(self,a):
        o=self.data.copy()
        for k,b in a.data.items():
            o[k]=o.get(k,P())+b
        return Rad(o)
    def __sub__(self,a):
        return self+a*(-1)
    def __mul__(self,a):
        if not isinstance(a,Rad):
            return Rad({key:value*a for key,value in self.data.items()})
        o={}
        for (k,i),x in self.data.items():
            for (h,j),y in a.data.items():
                z=(k+h,i+j)
                o[z]=o.get(z,P())+x*y
        return Rad(o)
    def integrate(self):
        return sum(a*moment(k,j) for (k,j),a in self.data.items())
    def diff(self):
        return Rad({(k,j):b*Q(-k,8) for (k,j),b in self.data.items()})+Rad(
                {(k,j-1):b*j for (k,j),b in self.data.items() if j})

@lru_cache(None)
def moment(k,j):
    assert j>=0 and k>0
    return Q(factorial(j))*Q(8,k)**(j+1)
def mon(j):
    return Rad({(0,j):1})
def upper(f):
    # Integral from r to infinity.
    s=Rad({})
    for (k,j),b in f.data.items():
        assert k>0 and j>=0
        s=s+Rad({(k,l):b*factorial(j)*Q(8,k)**(j+1-l)/factorial(l) for l in range(j+1)})
    return s
def lower(f):
    return mon(0)*f.integrate()-upper(f)
def pair(f,g,small=0,large=-1):
    # Integrate the smaller argument first in each half of the quadrant.
    a=mon(small)
    b=mon(large)
    return ((lower(f*a)*g+lower(g*a)*f)*b).integrate()
def poly():
    rates=(4,5,6,8,10,12,16,20,24,32)
    q=Rad({(k,0):sum(C[i][j]*basis[i]for i in range(4))/10**9 for j,k in enumerate(rates)})
    weight=mon(2)*4
    inverse=mon(-1)
    mass=q*q*weight
    N=mass.integrate()
    J=lower(mass)*inverse+upper(mass*inverse)
    D=pair(mass,mass)
    assert D==(J*mass).integrate()
    dq=q.diff()
    hq=(dq.diff()+inverse*dq*2)*Q(-1,2)-inverse*q
    G=(weight*dq*dq).integrate()
    H=G/2-(inverse*mass).integrate()
    assert H==(weight*q*hq).integrate()
    # Every denominator is a power of N.
    lam=H*N+t*D
    E=H*N+lam
    r=hq*(N**2)+(q*J)*(N*t)-q*lam
    assert (r*q*weight).integrate()==0
    eta2=(r*r*weight).integrate()
    coul2=pair(mass,mass,large=-2)
    T0=coul2*N**2-2*(mass*J*J).integrate()*N+D**2
    T1=coul2/9
    h1=Rad({(8,0):1})
    h2=Rad({(4,0):2,(4,1):-1})
    h3=Rad({(4,1):1})
    m1=weight*q*h1
    ov=m1.integrate()**2
    gap=-(N**2)/2-lam+Q(3,8)*ov*N
    low=P()
    for u,n in [(h1,1),(h2,32)]:
        a=q*u*weight
        # Expand the quadratic form with projections on both sides.
        c=a.integrate()
        low+=(N**2*pair(a,a)-2*c*N*(a*J).integrate()+c**2*D)/n
    a=q*h3*weight
    high=pair(a,a,1,-2)/288
    return [
        N,
        Q(121,100)*N-G,
        N**2-D,
        -Q(143,200)*N**2-E,
        ov-Q(983,1000)**2*N,
        gap-Q(9,100)*N**2,
        gap**2*N-9000000*eta2,
        N**4/100-t**2*T0,
        N**2/100-t**2*T1,
        Q(9,400)*N**3-t*low,
        Q(9,400)*N-t*high]

def verify():
    x=1+X
    data=[]
    for i,p in enumerate(poly(),1):
        assert p.degree()<=32
        # q(Y) = (1+Y)^32 p(Y/(1+Y)). The Bernstein coefficients of p
        # are the ordinary power coefficients of q divided by binomial(32,j).
        q=sum(a*(X**j)*(x**(32-j))for j,a in enumerate(p))
        b=[q[j]/comb(32,j)for j in range(33)]
        assert all(a>0 for a in b)
        data.extend(str(a) for a in b)
        m=min(b)*10**12
        print('PASS',i,'degree',p.degree(),'minimum (floored times 10^12)',m.floor(),flush=True)
    assert len(data)==363
    print('Bernstein SHA-256',hashlib.sha256(('\n'.join(data)+'\n').encode()).hexdigest())
if __name__=='__main__':
    verify()

"""Independent dyadic check at exponent one. Only Python integers are used.
Run with Python 3.10+ and assertions enabled. See the paper for the proof.
"""

S = 1 << 184
N = 20

def root3(n):
    assert n>0
    k = 1 << ((n.bit_length()+2)//3)
    while True:
        l = (2*k+n//(k*k))//3
        if l>=k:
            assert k**3<=n<(k+1)**3
            return k
        k = l

class D:
    """Closed [l/S,h/S]. Every denominator used in interval division is positive."""
    __slots__ = ('l','h')
    def __init__(self,l,h=None):
        if h is None:
            assert type(l) is int
            l = h = l*S
        assert type(l) is int and type(h) is int and l<=h
        self.l,self.h = l,h
    def __add__(self,o):
        if type(o) is int:
            o = D(o)
        return D(self.l+o.l,self.h+o.h)
    __radd__ = __add__
    def __neg__(self):
        return D(-self.h,-self.l)
    def __sub__(self,o):
        return self+(-o)
    def __rsub__(self,o):
        return (-self)+o
    def __mul__(self,o):
        if type(o) is int:
            return D(self.l*o,self.h*o) if o>=0 else D(self.h*o,self.l*o)
        a,b,c,d = self.l*o.l,self.h*o.l,self.l*o.h,self.h*o.h
        return D(min(a,b,c,d)//S,-(-max(a,b,c,d)//S))
    __rmul__ = __mul__
    def __truediv__(self,o):
        if type(o) is int:
            assert o>0
            return D(self.l//o,-(-self.h//o))
        assert o.l>0
        return D(self.l*S//(o.h if self.l>=0 else o.l),
                 -(-self.h*S//(o.l if self.h>=0 else o.h)))
    def root(self):
        return D(root3(self.l*S*S),root3(self.h*S*S)+1)
    def cap(self):
        x = max(abs(self.l),abs(self.h))
        return D(x,x)
    def pad(self,error):
        assert error.l>=0
        return D(self.l-error.h,self.h+error.h)

def prod(x,y,k,start=0):
    l,h = 0,0
    for i in range(start,k-start+1):
        a,b = x[i].l,x[i].h
        c,d = y[k-i].l,y[k-i].h
        t = a*c,b*c,a*d,b*d
        l += min(t)
        h += max(t)
    return D(l//S,-(-h//S))

def append_power(u,z,z2,y,n):
    # Solve z^3=u coefficient by coefficient, and form y=u*z.
    if n==0:
        z.append(u[0].root())
    else:
        known = prod(z,z,n,1)*z[0]+prod(z2,z,n,1)
        z.append((u[n]-known)/(3*z2[0]))
    z2.append(prod(z,z,n))
    y.append(prod(u,z,n))

def initial(a):
    # On the origin disk |r| <= 1/4 we have |u| <= 6.
    assert 4*S < a.l <= a.h < 5*S
    u,z,z2,y = [a],[],[],[]
    for n in range(N-1):
        append_power(u,z,z2,y,n)
        u.append((u[n]-prod(u,y,n))/((2*n+2)*(2*n+3)))
    # r0=1/32, squared radius ratio 1/64. The derivative tail
    # is bounded by 6*(4*N+4)*64^(-N).
    v = sum(c/(32**(2*j+1)) for j,c in enumerate(u))
    b = sum((2*j+1)*c/(32**(2*j)) for j,c in enumerate(u))
    return v.pad(D(12)/(64**N)),b.pad(D(6*(4*N+4))/(64**N))

def step(r,h,v,b):
    # Picard contraction in the ball |v(s)-v(r)| <= v(r)/2 on
    # the complex disk of radius R=16h. Check both strict inequalities.
    R = 16*h
    assert R.h<r.l and v.l>0
    B = v.cap()*3/2
    U = B/(r-R)
    Y = U*U.root()
    assert (R*b.cap()+R*R*B*(1+Y)/2).h*2 < v.l
    assert (R*R*(1+7*Y/3)/2).h < S
    V,u,z,z2,y = [v,b],[],[],[],[]
    for n in range(N-1):
        u.append((V[n]-(u[n-1] if n else 0))/r)
        append_power(u,z,z2,y,n)
        V.append((V[n]-prod(V,y,n))/((n+1)*(n+2)))
    # Taylor polynomials of v and v', and the integral of v^2.
    # Use Cauchy majorants B, B/R and B^2 on the disk.
    av,ab,ai = D(0),D(0),D(0)
    for j in reversed(range(N)):
        av = av*h+V[j]
        ab = ab*h+(j+1)*V[j+1]
        ai = ai*h+prod(V,V,j)/(j+1)
    den = 16**N
    return (av.pad(2*B/den),ab.pad((2*N+4)*B/R/den),
            (ai*h).pad(2*h*B*B/den))

def run(a,end,table=False):
    v,b = initial(a)
    # I omits the positive integral from 0 to 1/32.
    I = D(0)
    k = 64
    while k < 2048*end:
        width = min(16,1 << (k.bit_length()-7))
        assert k+width<=2048*end
        v,b,J = step(D(k)/2048,D(width)/2048,v,b)
        I = I+J
        k += width
        if table and k%2048==0:
            print('r',k//2048,'I lower/upper in millionths',
                  I.l*1000000//S,-(-I.h*1000000//S),flush=True)
    assert k==2048*end and v.l>0
    return v,b,I

def verify():
    lo,hi = D(4191723335)/10**9,D(4191723336)/10**9
    v,b,_ = run(lo,14)
    u = v/14
    up = (b-u)/14
    E = (up*up-u*u)/2+3*u*u*u*u.root()/10
    assert E.h < 0
    print('Lower shot has negative energy at 14.',flush=True)
    v,b,_ = run(hi,9)
    assert (v+b).h < 0
    print('Upper shot has v+b negative at 9.',flush=True)
    _,_,I = run(D(lo.l,hi.h),6,True)
    assert I.l*1000 > 5075*S
    # pi < 355/113. Thus 6*pi^2/M < 3*pi/(2*5.075) < 0.929.
    assert 3*355*1000**2 < 929*2*113*5075
    assert 929**2*21**3 < 1000**2*20**3
    print('Integral on [1/32,6] exceeds',I.l*1000000//S,'/ 1000000.')
    print('OK. Ratio < 929/1000. Kinetic improvement > 21/20.')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions.')
    verify()

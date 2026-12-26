"""Integer enclosures for the contact-number note. Run with Python 3.10 or newer.

Every computation affecting a comparison uses integers. Intervals enclose a real
quantity between lo/S and hi/S. Decimal displays use directed rounding too.
"""
from math import isqrt, comb

S = 10**20
N = 512
def require(test):
    if not test:
        raise ArithmeticError('failed enclosure or comparison')

def low(x):
    return x.lo if isinstance(x, I) else x*S

def high(x):
    return x.hi if isinstance(x, I) else x*S

class I:
    __slots__ = ('lo','hi')
    def __init__(self, lo, hi):
        require(type(lo) is int and type(hi) is int and lo <= hi)
        self.lo,self.hi = lo,hi

    def __neg__(self):
        return I(-self.hi,-self.lo)

    def __add__(self,b):
        return I(self.lo+low(b),self.hi+high(b))
    __radd__ = __add__

    def __sub__(self,b):
        return self+(-b)

    def __rsub__(self,b):
        return b+(-self)

    def __mul__(self,b):
        v=(self.lo*low(b),self.lo*high(b),self.hi*low(b),self.hi*high(b))
        return I(min(v)//S,-(-max(v)//S))
    __rmul__ = __mul__

    def __truediv__(self,b):
        require(low(b)>0)
        return self*I(S*S//high(b),-(-S*S//low(b)))

    def __rtruediv__(self,b):
        return I(low(b),high(b))/self

    def __pow__(self,n):
        require(type(n) is int and n>=0)
        v=I(S,S)
        for _ in range(n):
            v=v*self
        return v

    def __lt__(self,b):
        return self.hi < low(b)

    def __gt__(self,b):
        return self.lo > high(b)

    def __repr__(self):
        return '['+down(self)+', '+up(self)+']'

def rat(p,q=1):
    require(q>0)
    return I(p*S//q,-(-p*S//q))

def dec(t):
    q,r=divmod(abs(t),10**8)
    return ('-' if t<0 else '')+str(q)+'.'+str(r).zfill(8)

def down(x):
    return dec(low(x)*10**8//S)

def up(x):
    return dec(-(-high(x)*10**8//S))

def root(x):
    require(low(x)>=0)
    return I(isqrt(S*low(x)),isqrt(S*high(x))+1)

def cube_root(x):
    # Outward-rounded cube root of a positive interval.
    require(low(x)>0)
    def floor_root(a):
        lo,hi=0,max(S,a)+1
        goal=a*S*S
        while hi-lo>1:
            m=(hi+lo)//2
            if m*m*m>goal:
                hi=m
            else:
                lo=m
        return lo
    return I(floor_root(low(x)), floor_root(high(x))+1)

def minimum(x,y):
    return I(min(low(x),low(y)),min(high(x),high(y)))

def positive(x):
    return I(max(0,low(x)),max(0,high(x)))

def atan(x):
    # Halve the argument angle twice. Use the alternating arctan series.
    for _ in range(2):
        x=x/(1+root(1+x*x))
    require(x>0 and x<rat(1,2))
    v=rat(0)
    for k in range(36):
        v+=(-1)**k*x**(2*k+1)/(2*k+1)
    return 4*(v+I(0,high(x**73/73)))

def acos(x):
    require(x>0 and x<1)
    return atan(root(1-x*x)/x)

pi=4*atan(rat(1))
C=root(rat(2,3))
J=root(rat(1,3))
beta=acos(C)
area=2*pi*(1-C)
lens=2*pi/3-4*beta*C
delta=rat(7547,10000)
one=rat(1)

# Graph on the contact directions. Effective edge bounds in hundredths.
connected={5:800,6:1000,7:1300,8:1600,9:1900,10:2100,11:2346}
separate={6:800,7:1000,8:1300,9:1600,10:1900,11:2100}
def graph_constants():
    require(3*acos(rat(1,4))-pi<rat(813,1000))
    require(12*rat(813,1000)+2*pi/3<4*pi)
    require(3*acos(rat(1,3))-pi<rat(552,1000))
    require(root(2)/6<rat(24,100))
    require(4*atan(1/root(8))<rat(136,100))
    require(4/(9*root(3))<rat(26,100))
    require(6*(2*pi-5*acos(rat(1,3)))/root(2)>rat(54,100))
    for d in [10,11]:
        M=rat(connected[d],100)
        for m in range(connected[d]//100+1,3*d-5):
            h=3*d-6-m
            t=m-d+2-h
            require(t*rat(552,1000)+h*rat(136,100)+rat(52,100)*(m-M)<4*pi)
    # A component of size 1, 2, 3 or 4 has at most 0, 1, 3 or 6 edges.
    bounds={1:0,2:100,3:300,4:600,**connected}
    # For five points, a disconnected graph has at most six edges.
    for d in range(6,12):
        require(max(bounds[i]+bounds[d-i] for i in range(1,d))<=separate[d])
    # The only cases with a face of length five or more above the
    # proposed effective bound have at least k full triangular fans.
    for d,m,k in [(10,22,5),(11,25,6),(11,24,2)]:
        require(100*m-27*k<=connected[d])
    require(lens>0)

def deficit(u):
    return u*(4*pi-u)

def cos_sin_angle(f):
    # Radius of a spherical cap of area f.
    v=1-f/(2*pi)
    return v,root(1-v*v)

def polar_data(B):
    # a0 is beta plus the radius of a cap of area B.
    v,w=cos_sin_angle(B)
    c,s=C*v-J*w,J*v+C*w
    require(s>0)
    ell=2*pi*(1-s) if c.lo<0 else rat(0)
    if c.lo<0:
        require(c<0)
    return c,s,ell

def area_bound(d,m):
    return 4*pi-d*area+rat(m,100)*lens

def simple(B,R):
    # If exposure remains, the eroded cap radius is a0 - alpha.
    c,s,_=polar_data(B)
    v=1/(2*R)
    w=root(1-v*v)
    if c>v:
        return rat(0)
    require(c<v)
    return 2*pi*R*R*(1-c*v-s*w)

# q = tan(asin(sqrt(z))) / asin(sqrt(z)). Truncating both series gives
# a LOWER bound, since the termwise ratios 2*j+1 are increasing.
coeff=[rat(comb(2*j,j),4**j) for j in range(33)]
den=[a/(2*j+1) for j,a in enumerate(coeff)]
def q_lower(z):
    require(z>0 and z<1)
    # Nonnegative fixed-point Horner evaluations, numerator down and
    # denominator up. This routine returns a point lower bound.
    n,d=0,0
    for a,b in zip(reversed(coeff),reversed(den)):
        n=n*z.lo//S+a.lo
        d=-(-d*z.hi//S)+b.hi
    y=n*S//d
    require(y>S)
    return I(y,y)

def duration(B,t):
    c,s,ell=polar_data(B)
    require(ell<t and t<B)
    excess=rat(0)
    upper=rat(0)
    for integrate,left,right in [(False,ell,t),(True,t,B)]:
        h=(right-left)/N
        for i in range(N):
            f=left+i*h
            g=f+h
            # Lower endpoint values of q and cot on [f,g].
            v,w=cos_sin_angle(f)
            a=positive(c*v+s*w)
            b=s*v-c*w
            require(b>0 and b<2)
            q=q_lower(1/(4*b*b))
            Q=minimum(deficit(f),deficit(g))
            M=2*pi-g+a/b*root(Q)
            require(M>0)
            if integrate:
                upper+=h/root(Q+excess)
            excess+=2*h*(q-1)*M
    return upper

def run(k,R,U):
    v=pi/(6*delta)
    # Cube both sides of the positive lower bound for the surface coefficient.
    require(36*pi*v*v>(2*k*U)**3)
    for n in range(2,10):
        require(6*n-n*(n-1)//2>k*cube_root(n)**2)
    h=2*cube_root(delta)*(R-1/root(2))
    P=lambda n:k*(cube_root(n)+h)**2
    require(P(10)-10>rat(21,2) and P(38)-38<rat(21,2))
    require(h>rat(158 if k<4 else 116,1000))
    require(P(38)>48)
    print('h',h,'P(10)-10',P(10)-10,'P(38)-38',P(38)-38)
    alpha=acos(1/(2*R))
    require(alpha>beta and R>1/root(2))
    if k<4:
        require(2*R>rat(158731,100000))
    else:
        require(7*R*R>4)
    print('K',k,'R',R,'U',U,'alpha minus beta at least',down(alpha-beta))
    for d in range(6,12):
        inactive=simple(area_bound(d,separate[d]),R)/(12-d)
        require(inactive<U)
        B=area_bound(d,connected[d])
        t=(12-d)*U/(R*R)
        upper=duration(B,t)
        require(upper<alpha-beta)
        print(d,'B <=',up(B),'t >=',down(t),'disconnected <=',up(inactive),'duration <=',up(upper))

if __name__=='__main__':
    graph_constants()
    print('beta',beta,'cap area',area,'lens',lens)
    run(rat(39,10),rat(794,1000),rat(4858,10000))
    run(rat(4),rat(771,1000),rat(4737,10000))
    print('All enclosures passed.')

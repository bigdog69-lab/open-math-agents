"""Integer enclosures for the projected area note. Run with Python 3.10 or newer.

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

bounds=[0,0,100,300,500,700,1000,1200,1400,1650,1950,2250]
def geometry():
    # Basic triangular and quadrilateral bounds.
    require(3*acos(rat(1,4))-pi<rat(813,1000))
    require(8*rat(813,1000)+2*pi/3<4*pi)
    require(3*acos(rat(1,3))-pi<rat(552,1000))
    require(root(2)/6<rat(24,100))
    require(4*atan(1/root(8))<rat(136,100))
    require(4/(9*root(3))<rat(26,100))
    require(6*(2*pi-5*acos(rat(1,3)))/root(2)>rat(54,100))
    require(1/root(20)<rat(24,100))
    require(3*acos(rat(1,3))+2*acos(1/root(6))+rat(24,100)<2*pi)
    # Pentagonal faces. A cap at a vertex off the face.
    x=root(rat(3,8))
    phi=acos(x/root(3*(1-x*x)))
    gam=acos((rat(1,2)-x*x)/(1-x*x))
    two=4*pi*(1-x)-(2*pi-2*gam-4*x*phi)
    require(two>4)
    for D in [rat(0),rat(5,2)]:
        per=5*pi/3+D/(3*root(3))
        require(per<2*pi)
        small=2*pi-root((2*pi)**2-per**2)
        require(small<rat(2811,1000)+rat(347,1000)*D)
    # Sizes one through four have bounds 0,1,3,5.
    for n in range(5,12):
        require(max(bounds[i]+bounds[n-i] for i in range(1,n))<=bounds[n])
        require(max(bounds[i]+bounds[n+1-i] for i in range(2,n))<=bounds[n])
    # Faces of length at most five. Ignore cases with excess over 4.
    for n in range(7,12):
        faces=[]
        for m in range(bounds[n]//100+1,3*n-5):
            excess=3*n-6-m
            require(excess<=4)
            D=100*m-bounds[n]
            for p in range(excess//2+1):
                h=excess-2*p
                t=m-n+2-p-h
                if p*5+h*4<n and D<=54:
                    continue  # a vertex surrounded by triangles
                if p:
                    require(D<=250)
                coeff=sorted([240]*t+[260]*h+[347]*p,reverse=True)
                total=rat(552*t+1360*h+2811*p,1000)+rat(D*sum(coeff[:2]),100000)
                require(total<4*pi)
                faces.append(((552*t+1360*h+2811*p)*100+D*sum(coeff[:2]),m,t,h,p))
        mx,m,t,h,p=max(faces)
        print('d',n,'cases',len(faces),'max at m,t,h,p',m,t,h,p,'upper area x 100000',mx)
    require(lens>0 and area>1)

def point(k):
    return I(k,k)

def lower(x):
    return point(x.lo)

def check_area(d,B,t,alpha):
    c,s,ell=polar_data(B)
    require(ell<t and t<B and B<rat(65,10))
    require(4*area*(4*pi-B-area)>22)
    bins=[]
    for left,right in [(ell,t),(t,B)]:
        h=(right-left)/N
        for i in range(N):
            f=left+i*h
            v,w=cos_sin_angle(f)
            initial=lower(positive(c*v+s*w)/(s*v-c*w))
            bins.append((h,f+h,lower(minimum(deficit(f),deficit(f+h))),initial))
    # P^2 excess and cotangent lower bounds. All are point intervals.
    cnt=len(bins)
    E=[rat(0)]*(cnt+1)
    cot=[b[3] for b in bins]+[lower(root(2))]
    values=[]
    for it in range(4):
        updated=[rat(0)]
        for j,(h,b,Q,_) in enumerate(bins):
            p=lower(root(Q+E[j]))
            W=2*pi-b+cot[j]*p
            require(W>0)
            q=q_lower((1+cot[j]*cot[j])/4)
            updated.append(lower(updated[-1]+2*h*(q-1)*W))
        require(updated[-1]<22)
        E=updated
        # Bound the time from beta to every positive grid point.
        total=rat(0)
        for j in reversed(range(cnt)):
            h,b,Q,_=bins[j]
            if Q.lo==0:
                require(j==0)
                continue
            delta=h/root(Q+E[j])
            if j>=N:
                total+=delta
            if delta<1:
                # tan(delta) <= delta/(1-delta^2/2).
                tan_hi=point((delta/(1-delta**2/2)).hi)
                A=cot[j+1]
                improved=positive(A-tan_hi)/(1+A*tan_hi)
                cot[j]=point(max(cot[j].lo,improved.lo))
        values.append(up(total))
    print('d',d,'B <=',up(B),'t',str(t),'T <=',*values,flush=True)
    require(total<alpha-beta)

def run():
    geometry()
    R=rat(839,1000)
    V=rat(3566,10000)
    H=rat(52,100)
    alpha=acos(1/(2*R))
    require(2*R>rat(158731,100000))
    require(alpha>beta and 18*pi>(2*V*rat(538,100))**3)
    print('R',R,'V',V,'H',H,'alpha-beta >=',down(alpha-beta))
    for d,milli in enumerate([44000,35000,25395,17685,11110,5287],6):
        t=rat(milli,10000)
        require(t<2*pi)
        per=R**2*t/(12-d)
        require(per<H and per*(1-t/(4*pi))<V)
        check_area(d,area_bound(d,bounds[d]),t,alpha)
    # B_L(n0)/n0^(2/3) > q. Isolate (18*pi)^(1/3) and cube.
    b=9/(pi*root(6))
    for k,L,threshold in [(3,43,417),(4,130,494),(5,410,523),
                          (6,1300,533),(8,13000,537),(9,41000,538)]:
        a=1-rat(1,L)
        q=rat(threshold,100)
        scale=10**k
        lhs=a*a-q*b*H*L/(a*scale)
        rhs=q*(2*V+6*R*H/L)
        require(scale>q and lhs>0 and 18*pi*lhs**3>rhs**3)
        print('n >= 10^'+str(3*k),'L',L,'coefficient >',down(q))
    print('All integer enclosures passed.')

if __name__=='__main__':
    run()

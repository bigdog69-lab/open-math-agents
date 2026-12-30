"""Exact rational radial arithmetic. The unit of exponential decay is 1/8."""
from fractions import Fraction as F
from math import factorial as fact
from functools import lru_cache
from math import comb,prod
if not __debug__:
    raise SystemExit("Enable assertions.")
# A dictionary maps (k,d) to the coefficient of r^d exp(-kr/8).
def plus(*ps):
    out={}
    for p in ps:
        for k,c in p.items():
            out[k]=out.get(k,0)+c
    return {k:c for k,c in out.items() if c}
def times(p,q):
    out={}
    for (a,i),c in p.items():
        for (b,j),d in q.items():
            k=(a+b,i+j)
            out[k]=out.get(k,0)+c*d
    return {k:c for k,c in out.items() if c}
def scale(p,c,m=0):
    return {(k,d+m):x*c for (k,d),x in p.items() if x*c}
@lru_cache(None)
def moment(k,d):
    assert k>0 and d>=0
    return F(fact(d)*8**(d+1),k**(d+1))
def integral(p):
    return sum(x*moment(k,d) for (k,d),x in p.items())
@lru_cache(None)
def triangle(u,a,v,b):
    """Integral of x^a e^{-ux/8} y^b e^{-vy/8} over 0 < x < y."""
    assert a>=0 and b>=0 and min(u,v)>0
    return sum(F(fact(b),fact(j))*F(8,v)**(b-j+1)*moment(u+v,a+j)
               for j in range(b+1))
def quadratic(p,i,j):
    """Integral of p(x) p(y) min(x,y)^i max(x,y)^j."""
    return 2*sum(c*d*triangle(u,a+i,v,b+j)
        for (u,a),c in p.items() for (v,b),d in p.items())
def radialproduct(p,q):
    return scale(times(p,q),4,2)
def measure(p):
    return radialproduct(p,p)
def work(t,coeff):
    exps=[4,5,6,8,10,12,16,20,24,32]
    assert len(coeff)==len(exps) and all(isinstance(c,F) for c in coeff)
    q={(a,0):F(c) for a,c in zip(exps,coeff) if c}
    N=integral(measure(q))
    assert N>0
    rho=scale(measure(q),1/N)
    J={(0,-1):F(1)}
    for (a,d),v in rho.items():
        assert d==2
        m=v*moment(a,d)
        J[(a,-1)]=-m
        J[(a,0)]=-m*F(a,16)
    D=integral(times(rho,J))
    hq={}
    dq={}
    for (k,j),c in q.items():
        a=F(k,8)
        hq[k,-1]=c*(a-1)
        hq[k,0]=-c*a*a/2
        dq[k,0]=-c*a
    h=integral(radialproduct(q,hq))/N
    kin=integral(measure(dq))/N
    assert h==kin/2-integral(scale(rho,1,-1))
    lam=h+D*t
    E=h+lam
    residual=plus(hq,scale(times(q,J),t),scale(q,-lam))
    assert integral(radialproduct(q,residual))==0
    variance=integral(measure(residual))/N
    # The exact radial functions of the first two hydrogen levels, with
    # normalization by sqrt(pi*n) and spherical harmonics of mean square 1.
    orbital=[({(8,0):1},1),({(4,0):2,(4,1):-1},32),({(4,1):1},96)]
    A=F()
    for j,(f,n) in enumerate(orbital):
        assert integral(measure(f))==n
        g=radialproduct(q,f)
        if j<2:
            c=integral(g)
            if j==0:
                ov=c*c/(N*n)
                assert c!=0
            g=plus(g,scale(rho,-c))
            assert integral(g)==0
            A+=quadratic(g,0,-1)/(N*n)
        else:
            B=quadratic(g,1,-2)/(3*N*n)
    U=quadratic(rho,0,-2)
    A2=U-2*integral(times(rho,times(J,J)))+D*D
    B2=U/9
    assert D==quadratic(rho,0,-1)
    return dict(N=N,lam=lam,E=E,kin=kin,D=D,err2=variance,ov=ov,rad=A,ang=B,rad2=A2,ang2=B2)


# Cubic interpolation in t at 0,1/6,2/6,3/6.
TABLE=[
    [0,0,0,1000000000,0,0,0,0,0,0],
    [2685084,-38138314,197462351,946175795,-536048651,431684704,-130401017,121431148,-52048489,2334618],
    [2571410,-42428684,433198251,447886311,-277522261,329726541,-37996767,71723946,-34539529,-757292],
    [-3030308,97037046,399240472,32253255,198787361,16419603,137545315,-41964074,9803608,-5822390],
]
def coeffs(t):
    return [sum(a*prod((6*t-k)/(j-k) for k in range(4) if k!=j)
                for j,a in enumerate(col))/10**9 for col in zip(*TABLE,strict=True)]

def tests(t):
    assert isinstance(t,F)
    r=work(t,coeffs(t))
    n=r['N']
    g=-F(1,8)-r['lam']-F(3,8)*(1-r['ov'])
    pairs={
     'positive norm':n,
     'gradient':(F(121,100)-r['kin'])*n,
     'direct':(1-r['D'])*n**2,
     'trial energy':(-F(143,200)-r['E'])*n**2,
     'overlap':(r['ov']-F(983,1000)**2)*n,
     'gap':(g-F(9,100))*n**2,
     'residual':(g*g-3000**2*r['err2'])*n**5,
     'radial norm':(F(1,100)-t*t*r['rad2'])*n**4,
     'higher norm':(F(1,100)-t*t*r['ang2'])*n**2,
     'radial low':(F(9,400)-t*r['rad'])*n**3,
     'higher low':(F(9,400)-t*r['ang'])*n,
    }
    assert all(isinstance(q,F) for q in pairs.values())
    return pairs

def bernstein(y):
    """From equally spaced samples of a polynomial on [0,1] to Bernstein form."""
    d=len(y)-1
    # Newton forward differences, in the power basis of X, samples at X=j/d.
    values=list(y)
    coef=[F(0)]*(d+1)
    basis=[F(1)]
    for i in range(d+1):
        for j,v in enumerate(basis):
            coef[j]+=values[0]*v
        values=[b-a for a,b in zip(values,values[1:])]
        new=[F(0)]*(len(basis)+1)
        for j,v in enumerate(basis):
            new[j]-=v*i/(i+1)
            new[j+1]+=v*d/(i+1)
        basis=new
    b=[sum(coef[k]*F(comb(j,k),comb(d,k)) for k in range(j+1)) for j in range(d+1)]
    # Independent direct evaluation check at all interpolation nodes.
    for j,v in enumerate(y):
        assert sum(b[k]*comb(d,k)*j**k*(d-j)**(d-k) for k in range(d+1))==v*d**d
    return b

def certify(b,depth=0):
    if min(b)>0:
        return 1,min(b),depth
    assert depth<10
    corners=[b]
    while len(corners[-1])>1:
        a=corners[-1]
        corners.append([(u+v)/2 for u,v in zip(a,a[1:])])
    n,l,d=certify([v[0] for v in corners],depth+1)
    m,r,e=certify([v[-1] for v in reversed(corners)],depth+1)
    return n+m,min(l,r),max(d,e)

def consequences():
    x=F(1,1500)
    assert 2*x*x < F(1,1000)**2
    assert x*x+2*x*F(1,8000) < ((F(2,1000)-F(11,10)*x*x)/2)**2
    assert F(1,1000)*F(2,1000)<F(3,2000)**2
    b=F(1,16)
    a=F(5,72)
    margin=F(143,200)-F(5,8)-F(3,8)*(1-F(982,1000)**4)
    assert margin>b+F(1,1000)
    assert (F(1,10)+F(9,400)*a/b)/(b+a) < F(98,100)**2
    assert F(1,2)*F(1,400)**2/b < F(1,100)**2
    print("PASS scalar implications")

def verify():
    degree=32
    # X=2t. The highest possible degree is 2*(5*3+1)=32.
    samples=[tests(F(i,2*degree))for i in range(degree+1)]
    import hashlib
    data=[]
    for tag in samples[0]:
        b=bernstein([v[tag] for v in samples])
        assert min(b)>0
        data.extend(str(a)for a in b)
        n,m,d=certify(b)
        # Print a rounded-down positive bound as a convenience.
        assert m*10**12>=1
        print('PASS',tag,'intervals',n,'depth',d,'lower numerator / 10^12',int(m*10**12))
    assert len(data)==363
    print('Bernstein SHA-256',hashlib.sha256(('\n'.join(data)+'\n').encode()).hexdigest())
    consequences()
    print('PASS all real t in [0,1/2]')

if __name__=='__main__':
    verify()

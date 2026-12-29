"""Validated radial solutions for the one-bound-state Lieb-Thirring constant.
The standalone check needs only Python 3.10+ with python-flint 0.9.0.
"""
from flint import arb, ctx

ctx.prec = 208
N = 32
K = 32
def ball(rad):
    return arb(0,rad.abs_upper())

def power_coeff(u,z,p,k):
    # z(s)=u(s)^p, via u z'=p u' z
    if k == 0:
        assert u[0]>0
        return u[0]**p
    return sum(((1+p)*j-k)*u[j]*z[k-j] for j in range(1,k+1))/(k*u[0])

def conv(x,y,n):
    return sum(x[j]*y[n-j] for j in range(n+1))

def start(a,p):
    # u(r)=sum b_n (r^2)^n. On |r|<=1/4, |u|<6 by contraction.
    assert a>2 and a<5 and 1<p and p<=arb(3)/2
    r = arb(1)/32
    x = (4*r)**2
    u,z = [a],[]
    for j in range(K-1):
        z.append(power_coeff(u,z,1+p,j))
        u.append((u[j]-z[j])/((2*j+2)*(2*j+3)))
    v = r*sum(c*r**(2*j) for j,c in enumerate(u))
    b = sum((2*j+1)*c*r**(2*j) for j,c in enumerate(u))
    I = sum(conv(u,u,j)*r**(2*j+3)/(2*j+3) for j in range(K))
    return (v+ball(6*r*x**K/(1-x)),
            b+ball(6*x**K*((2*K+1)/(1-x)+2*x/(1-x)**2)),
            I+ball(36*r**3*x**K/(1-x)))

def jet(r,V,B,p,n):
    # v=r*u, b=v', I'=v^2. Supply coefficients up to index n.
    v,u,z = [V,B],[],[]
    for j in range(n):
        u.append((v[j]-(u[j-1] if j else 0))/r)
        z.append(power_coeff(u,z,p,j))
        v.append((v[j]-conv(v,z,j))/((j+1)*(j+2)))
    return v

def advance(r,h,v,b,I,p):
    # A priori estimates on the whole interval, checked strictly.
    assert v>0 and r>0 and h>0
    F = 2*v*(1+(2*v/r)**p)
    B = b + ball(h*F)
    change = h*B.abs_upper()
    assert change < v
    V = v + ball(change)
    assert V>0
    local = jet(r,v,b,p,N-1)
    whole = jet(r.union(r+h),V,B,p,N)
    # Use separate order-N Lagrange remainders for v, b and I.
    A = whole[N]
    C = (N+1)*whole[N+1]
    J = conv(whole,whole,N-1)/N
    for j in range(N-1,-1,-1):
        A = local[j]+h*A
        C = (j+1)*local[j+1]+h*C
        J = (conv(local,local,j-1)/j if j else I)+h*J
    return A,C,J

def integrate(a,p,end):
    # Time in units of 1/512, exactly representable in binary.
    v,b,I = start(a,p)
    k = 16
    assert end>=1 and end*512==int(end*512)
    stop = int(end*512)
    while k<stop:
        step = min(16,1<<(k.bit_length()-5),stop-k)
        r,h = arb(k)/512,arb(step)/512
        v,b,I = advance(r,h,v,b,I,p)
        k += step
    return v,b,I

def enclose(gamma,center,side):
    # These decimals specify exact real inputs, enclosed by Arb.
    g = arb(gamma)
    p = 2/(g+arb(1)/2)
    a = arb(center)
    lo,hi = a-arb('1e-25'),a+arb('1e-25')
    assert lo < hi

    # First shot. A positive solution with negative energy cannot hit zero.
    r = 31
    v,b,_ = integrate(lo,p,r)
    u = v/r
    E = ((b-u)/r)**2/2 + u**(p+2)/(p+2) - u**2/2
    assert v>0 and E < -arb('1e-30')

    # Second shot. The upper comparison with y''=y forces a zero.
    v,b,_ = integrate(hi,p,20)
    assert v>0 and v+b < -arb('1e-19')
    print('gamma',gamma,'E_low(31)',E.str(8),'v_high(20)+b_high(20)',(v+b).str(8))

    # The separating decaying solution starts somewhere in this entire box.
    r = 16
    v,b,I = integrate(lo.union(hi),p,r)
    assert 0 < v and v/r < 1
    c = (1-(v/r)**p).sqrt()
    assert 0 < c < 1
    tail = (v*v/2).union(v*v/(2*c))
    M = 4*arb.pi()*(I+tail)
    ratio = (4*arb.pi())**(arb(3)/2)*(g+arb(5)/2).gamma()/(g+1).gamma()*g/(g+arb(3)/2)/M
    assert M>0 and ratio>0
    print('mass',M.str(25),'ratio',ratio.str(25),flush=True)
    if side==0:
        assert gamma=='1'
        assert arb('63.7831157844025807097') < M < arb('63.7831157844025807099')
        assert arb('0.92842166266542177394') < 6*arb.pi()**2/M < arb('0.92842166266542177396')
        assert arb('0.92842166266542177394') < ratio < arb('0.92842166266542177396')
        assert ratio < arb('0.929')
        assert (1/ratio)**(arb(2)/3) > arb(21)/20
    else:
        assert side*(ratio-1) > arb('1e-21')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions.')
    enclose('1','4.19172333510810672580663657154',0)
    enclose('0.86268921906805200608','4.2045247737187834905566598101',1)
    enclose('0.86268921906805200609','4.2045247737187834905553279552',-1)
    print('OK. All shots, mass bounds and comparisons verified.')

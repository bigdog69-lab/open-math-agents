"""Independent numerical check using python-flint 0.9.0 and Arb.

Uses direct inverse trigonometric functions and 1024 subdivisions on each
range. No dependency on check.py or its tables of numerical results.
"""
from flint import arb as A, ctx

ctx.prec = 160
def verify(ok):
    if not ok:
        raise ArithmeticError('failed Arb comparison')

pi = A.pi()
beta = (A(1)/3).acos()/2
rho = lambda f: 2*(f/(4*pi)).sqrt().asin()
area = lambda s: 4*pi*(s/2).sin()**2
c = beta.cos()
phi = ((pi/6).tan()*beta.cot()).acos()
gamma = ((A(1)/2-c*c)/(beta.sin()**2)).acos()
lens = 4*phi*(1-c) - 2*(2*phi+gamma-pi)
def start(n,m):
    return 4*pi - n*area(beta) + A(m)*lens

def duration(stop, initial):
    base = rho(initial)+beta
    lower = area(base-pi/2) if base>pi/2 else A(0)
    verify((base>pi/2 or base<pi/2) and lower<stop<initial)
    E, T = A(0), A(0)
    steps = 1024
    for part,(lo,hi) in enumerate(((lower,stop),(stop,initial))):
        for j in range(steps):
            a = (lo*(steps-j)+hi*j)/steps
            b = (lo*(steps-j-1)+hi*(j+1))/steps
            r = base-rho(a)
            # In the first bin r can be exactly pi/2.
            cot = A(0) if (part==0 and j==0 and base>pi/2) else r.cot()
            ang = (1/(2*r.sin())).asin()
            q = ang.tan()/ang
            Q = (2*pi)**2 - (a-2*pi).abs_upper().max((b-2*pi).abs_upper())**2
            if a.is_zero():
                Q = A(0)
            verify(Q>=0 and cot>=0 and q>1)
            bracket = 2*pi-b+cot*Q.sqrt()
            verify(bracket>0)
            if part==1:
                T += (b-a)/(Q+E).sqrt()
            E += 2*(b-a)*bracket*(q-1)
    return T

def verify_case(K,r,U):
    R=A(r)
    K=A(K)
    U=A(U)
    alpha=(1/(2*R)).acos()
    delta=A('0.7547')
    surf=(36*pi*(pi/6/delta)**2).root(3)
    verify(surf>2*K*U)
    print('K',K.str(5),'gap in surface coefficient', (surf-2*K*U).str(8))
    h=2*delta.root(3)*(R-1/A(2).sqrt())
    verify(h>A('0.158' if K<4 else '0.116'))
    verify(K*(A(10).root(3)+h)**2>A('20.5'))
    verify(48<K*(A(38).root(3)+h)**2<A('48.5'))
    for n,edges in enumerate([10,13,16,19,21,'23.46'],6):
        m = [8,10,13,16,19,21][n-6]
        remain = beta+rho(start(n,m))-alpha
        verify(remain>0)
        bound = R**2*area(remain)/(12-n)
        verify(bound<U)
        limit = duration(U*(12-n)/R**2,start(n,edges))
        verify(limit<alpha-beta)
        print(n,'duration',limit.str(10),'gap', (alpha-beta-limit).str(8))

verify_case('3.9','0.794','0.4858')
verify_case(4,'0.771','0.4737')
print('All Arb comparisons passed.')

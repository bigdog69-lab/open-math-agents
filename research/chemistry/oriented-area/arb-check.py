"""Cross-check by direct trigonometry with python-flint 0.9.0 and Arb.

Uses different bins, exact functions of small angles and a third iteration.
Requires neither check.py nor its outputs. Usage: python3 arb-check.py
"""
from flint import arb as A, ctx
ctx.prec=160
def verify(b):
    if not b:
        raise ArithmeticError('comparison failed')

pi=A.pi()
R=A('0.839')
alpha=(1/(2*R)).acos()
beta=(A(1)/3).acos()/2
cap=lambda x:4*pi*(x/2).sin()**2
rho=lambda y:2*(y/(4*pi)).sqrt().asin()
def overlap(r):
    phi=(r.cot()*(pi/6).tan()).acos()
    eta=2*(1/(2*r.sin())).asin()
    return 4*phi*(1-r.cos())-2*(2*phi+eta-pi)
def one(d,m,t):
    B=4*pi-d*cap(beta)+A(m)*overlap(beta)
    u=beta+rho(B)
    verify(u>pi/2 or u<pi/2)
    ell=cap(u-pi/2) if u>pi/2 else A(0)
    verify(ell<t<B)
    k=768
    points=[(a*(k-j)+b*j)/k for a,b in ((ell,t),(t,B)) for j in range(k)]+[B]
    # The denominator is bounded below by a concave quadratic at the endpoints.
    base=[f*(4*pi-f) for f in points]
    r=[u-rho(f) for f in points]
    if u>pi/2:
        r[0]=pi/2
    excess=[A(0)]*len(points)
    for it in range(3):
        E=[A(0)]
        for j in range(2*k):
            right=points[j+1]
            angle=(1/(2*r[j].sin())).asin()
            Q=base[j].min(base[j+1])
            known=(Q+excess[j]).sqrt()
            C=A(0) if j==0 and u>pi/2 else r[j].cot()
            W=2*pi-right+C*known
            verify(C>=0 and W>0 and angle>0 and angle<pi/2)
            E.append(E[-1]+2*(right-points[j])*W*(angle.tan()/angle-1))
        verify(E[-1]<22<4*cap(beta)*(4*pi-B-cap(beta)))
        excess=E
        duration=A(0)
        for j in reversed(range(1,2*k)):
            P=(base[j].min(base[j+1])+E[j]).sqrt()
            duration+=(points[j+1]-points[j])/P
            r[j]=r[j].min(beta+duration)
            if j==k:
                target=duration
    verify(target<alpha-beta)
    H=R**2*t/(12-d)
    V=H*(1-t/(4*pi))
    verify(t<2*pi and H<A('0.52') and V<A('0.3566'))
    print('degree',d,'duration',target.str(11),'flux per deficit',V.str(10))

def run():
    verify(2*R>A('1.58731') and (18*pi).root(3)/(2*A('0.3566'))>A('5.38'))
    x=(A(3)/8).sqrt().acos()
    verify(2*cap(x)-overlap(x)>4)
    for D in (A(0),A('2.5')):
        p=5*pi/3+D/(3*A(3).sqrt())
        verify(p<2*pi and cap((p/(2*pi)).asin())<A('2.811')+A('0.347')*D)
    print('alpha minus beta', (alpha-beta).str(11))
    for d,(m,t) in enumerate(zip(('10','12','14','16.5','19.5','22.5'),
                               ('4.4','3.5','2.5395','1.7685','1.111','0.5287')),6):
        one(d,m,A(t))
    C=(18*pi).root(3)
    V=A('0.3566')
    H=A('0.52')
    for e,L,q in zip([9,12,15,18,24,27],[43,130,410,1300,13000,41000],
             ['4.17','4.94','5.23','5.33','5.37','5.38']):
        a=1-1/A(L)
        X=A(10**e).root(3)
        result=C*a**2/(2*V+6*R*H/L+C*9*H*L/(pi*A(6).sqrt()*a*X))
        verify(X>A(q) and result>A(q))
        print('at 10^'+str(e),'coefficient',result.str(11))
    print('All Arb checks passed.')

if __name__=='__main__':
    run()

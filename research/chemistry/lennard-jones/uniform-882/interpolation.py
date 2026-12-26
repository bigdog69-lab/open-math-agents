"""Separate check of the sparse branch via inversion and Bernstein interpolation.

Follows the alternative described in section 4 of Zhang and Cui, PC-90225 #2886.
The interval endpoints, polynomial evaluations and matrix operations are rational.
"""
from math import comb
from flint import fmpq as Q, fmpq_mat

q = Q(441,500)**6
a = Q(81,100)
tau = Q(9,64)
ell = Q(1,8)
mu = Q(23,20)*q
levels = [(Q(h,100),Q(103*m,100000))
          for h,m in [(85,330),(100,128),(120,110),(140,74),(160,74),(180,5)]]


def supply(r):
    rings = sum(w*max(0,a*a-(r-h)**2)/(4*h*r) for h,w in levels)
    # Unit inversion changes the measure on the exterior to constant density.
    # The image of the sample ball meets the ball of radius 1/2 in a lens.
    u = Q(1,2)
    b = a/(r*r-a*a)
    d = r/(r*r-a*a)
    if d >= u+b:
        return rings
    if d+b <= u:
        return rings + mu*(b/a)**3
    volume_over_pi = ((b+u-d)**2 * (d*d+2*d*(b+u)-3*(b-u)**2))/(12*d)
    return rings + (3*mu/(4*a**3))*volume_over_pi


def cleared(r,z):
    f = max(-r,-r*r/2)
    xi = f+z*(r-f)
    moved = r*r+2*tau*xi+tau*tau
    if moved<=0:
        raise ArithmeticError("nonpositive distance")
    v = moved**-6-q*moved**-3-2*(r**-12-q*r**-6)
    v += ell*xi*(12*r**-14-6*q*r**-8)
    return (supply(r)-v)*r**14*moved**6*(r+a)**4


def nodes(n):
    return [Q(i,n) for i in range(n+1)]


def inverse(n):
    return fmpq_mat([[comb(n,i)*x**i*(1-x)**(n-i) for i in range(n+1)]
                      for x in nodes(n)]).inv()


def prove():
    if not (4*a*a < 3*(1-tau+tau*tau) and q<Q(12,25)):
        raise ArithmeticError("packing")
    c = 2+a
    if not 1+6*abs(ell-tau)/c+3*(tau/c)**2*(1-tau/c)**-8 <= Q(23,20):
        raise ArithmeticError("exterior")
    gap = 1-q+q*q/2+ell*(12-6*q)-2*(sum(w for _,w in levels)+mu/(8*a**3))
    if gap<=0:
        raise ArithmeticError("budget")
    xmat,ymat = inverse(31),inverse(7)
    boundaries = sorted({Q(1),Q(2),2-a,c}|
                        {h+e*a for h,_ in levels for e in [-1,1] if 1<h+e*a<c})
    count = 0
    for a0,b0 in zip(boundaries,boundaries[1:]):
        mid=(a0+b0)/2
        for lo,hi in [(a0,mid),(mid,b0)]:
            vals=fmpq_mat([[cleared(lo+t*(hi-lo),z) for z in nodes(7)] for t in nodes(31)])
            coeff=xmat*vals*ymat.transpose()
            if not all(coeff[i,j]>0 for i in range(32) for j in range(8)):
                raise ArithmeticError(("failed",lo,hi))
            count+=1
    print(count,"rectangles with positive Bernstein coefficients, margin",gap)


if __name__=="__main__":
    prove()

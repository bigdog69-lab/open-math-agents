"""Helium exchange bounds for integer charges 2..34. Python 3, exact arithmetic.
All integrals are in scaled coordinates r=Z|x|. A radial orbital is
Q(r)/sqrt(pi*N), Q(r)=sum d exp(-s*r), N=int 4*r^2*Q(r)^2 dr.
No sampling or floating-point arithmetic is used.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial as fact

a = F(61,100)
def trial(z):
    t = F(1,z)
    if z == 2:
        Q = [(F(7,10),1), (F(83,80),F(1153,2000)),
             (F(137,80),F(4443,10000)), (F(319,80),-F(8,625))]
        return Q,F(9,25),-F(7,100),F(7,25)
    Q = [(1-t*(F(59,100)-t/10),1), (F(39,25)-t/5,t*(F(53,50)+t/4))]
    return Q,F(2,5),-F(9,100),F(3,4)-F(9,10)*t

def M(k,u):
    """Integral of r^k exp(-u*r) on the positive ray."""
    assert k>=0 and u>0
    return F(fact(k),1)/u**(k+1)

def tri(i,j,u,v):
    """Integral over 0<r<s of r^i s^j exp(-u*r-v*s).
    Subtract the contribution of the upper r-tail."""
    return M(i,u)*M(j,v)-sum(F(fact(i),fact(k))*M(k+j,u+v)/u**(i+1-k)
                               for k in range(i+1))

def energy(Q,N,t):
    # Multiply all functions by r*sqrt(pi*N).  A triple (s,A,B)
    # represents (A+B*r)*exp(-s*r).
    def pair(X,Y):
        return 4*sum(x*y*M(i+j,s+d) for s,*c in X for d,*e in Y
                      for i,x in enumerate(c) for j,y in enumerate(e))
    q = [(s,0,d) for s,d in Q]
    assert pair(q,q)==N
    h = [(s,(s-1)*d,-s*s*d/2) for s,d in Q]
    # Unit total mass gives the constant coefficient of r J_q.
    J = [(s,t*d,0) for s,d in Q]
    for (s,d),(w,c),(u,e) in product(Q,repeat=3):
        k = w+u
        r0 = -8*t*c*e*d/(N*k**3)
        J.append((s+k,r0,r0*k/2))
    lam = pair(q,h+J)/N
    cross = pair(q,[(1,0,1)])
    gap = -F(1,8)-F(3,8)*(1-cross*cross/N)-lam
    residual = h+J+[(s,0,-lam*d) for s,d in Q]
    # Collect common exponents, preserving the function exactly.
    U = {}
    for s,A,B in residual:
        x,y=U.get(s,(0,0))
        U[s]=(x+A,y+B)
    R = [(s,x,y) for s,(x,y) in U.items()]
    assert pair(q,R)==0
    return gap,pair(R,R)/N

def check(z):
    Q,A,B,c=trial(z)
    t=F(1,z)
    assert all(s>0 for s,d in Q)
    P=[(s+u,4*d*v) for (s,d),(u,v) in product(Q,repeat=2)]
    N=sum(d*M(2,s) for s,d in P)
    assert N>0
    # The angular bound uses absolute values before grouping powers.
    angular=F(2,5)*sum(abs(d)*M(2,s) for s,d in P)/N
    # On r<s the centered kernel is 1/s-2*A-B*(r+s).
    terms=[(0,-1,1),(0,0,-2*A),(1,0,-B),(0,1,-B)]
    C={}
    for (i,j,d),(k,l,v) in product(terms,repeat=2):
        idx=(3+i+k,3+j+l)
        C[idx]=C.get(idx,0)+d*v
    hs=2*sum(d*v*sum(u*tri(i,j,s,w) for (i,j),u in C.items())
              for (s,d),(w,v) in product(P,repeat=2))/N**2
    ell=sum(d*(A*A*M(3,s)+2*A*B*M(4,s)+B*B*M(5,s))for s,d in P)/N
    sigma=1-8*a*c*sum(d*M(2,a+s)for s,d in Q)+c*c*sum(d*M(3,s)for s,d in P)
    R=c*c*N
    gap,r2=energy(Q,N,t)
    b,d,w=(F(1,1000),F(1,25),F(97,100)) if z==2 else (F(1,50),F(1,5),F(87,100))
    assert gap>0 and 0<=4*r2<=b*b*gap**2
    assert 0<=hs<=F(19,100)**2 and 0<=ell<=F(1,10)
    assert 0<=angular<=F(81,200)
    assert 0<=sigma<=F(1,6) and 0<=R<=F(2,3)
    assert a*F(21,20)*sigma<=F(107,1000) and a*21*R<=9
    tau=t*(1+d)
    assert F(107,1000)+tau/5<=w*(2*a-1) and tau*F(81,200)<=w*(2*a-1)
    assert (16*(9+10*tau)+30*t*(1+1/d))*b*b<=1-w
    return N,gap,r2,hs,ell,angular,sigma,R

if __name__=='__main__':
    assert __debug__, 'run without optimization'
    print("Z  floors in units 10^-12 of N, gap, residual^2, HS^2, ell, angular, sigma, R")
    for z in range(2,35):
        print(z,*(int(x*10**12) for x in check(z)))
    print("PASS 33 charges")

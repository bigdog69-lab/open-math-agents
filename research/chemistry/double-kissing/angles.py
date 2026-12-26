"""Check exported angular bounds using a different argument with rational arithmetic.

Usage: ./tables > tables.txt && python3 angles.py tables.txt
"""
from fractions import Fraction as F
from math import factorial as fac
import sys

T, S, U = 131072, 1024, 1 << 48

def check(test):
    if not test:
        raise ArithmeticError("failed table check")

def atan_bounds(n):
    # Alternating series at 1/n, ending with a negative term.
    a=sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(12))
    return a, a+F(1,25*n**25)

def check_pi():
    # Machin's formula pi = 16 atan(1/5) - 4 atan(1/239).
    a,b=atan_bounds(5)
    c,d=atan_bounds(239)
    check(F(314159,100000)<16*a-4*d<16*b-4*c<F(355,113))
    check(F(355,113)**2<F(986961,100000))

def check_cosines(cs):
    # The actual shorter angle is at most (k+1) ticks. For k below
    # half a turn minus one, x = 710*(k+1)/(113*T) is an upper bound
    # still below pi. The Taylor sum through -x^22/22! bounds cos x
    # from below since the remaining terms alternate and decrease.
    den=113*T
    check(710*(T//2-1)*100000<314159*den)
    base=fac(22)*den**22
    coeff=[(-1)**j*(base//(fac(2*j)*den**(2*j))) for j in range(12)]
    lower=[]
    for k,c in enumerate(cs):
        check(-U<=c<=U and (k==0 or c<=cs[k-1]))
        if k>=T//2-1:
            check(c==-U)
            lower.append(-U)
            continue
        y=(710*(k+1))**2
        p=0
        for term in reversed(coeff):
            p=p*y+term
        check(c*base<=p*U)
        lower.append((p*U)//base)
    return lower

def check_gap(cs,n,d,g):
    check(d>=0 and 0<=g<=T//2+1)
    if g>T//2:
        check(n < -d)
        return
    check(n*U>=d*cs[g])
    if g>0:
        check(n*U<d*cs[g-1])

def main(f):
    check_pi()
    cs=[int(next(f)) for _ in range(T//2+1)]
    tight=check_cosines(cs)
    pts=sorted(set(range(0,1774,4)) | {0,274,740,1024,1162,1774})
    check(len(pts)==int(next(f)))
    num=0
    for i,p in enumerate(pts):
        for q in pts[:i+1]:
            a,b,g,m=map(int,next(f).split())
            check((a,b)==(p,q))
            # a height is h/l and a transverse radius r/l.
            h,r,l=S*S-p*p,2*S*p,S*S+p*p
            k,t,j=S*S-q*q,2*S*q,S*S+q*q
            check_gap(cs,l*j-2*h*k,2*r*t,g)
            check_gap(cs,(l+h)*(j+k),r*t,m)
            # Extra margins for bonds up to 1 + 10^-7. A failed
            # angular test must still fail after the stated relaxations.
            if g:
                z=tight[min(g-1,T//2)]
                check(10**7*(2*r*t*z-(l*j-2*h*k)*U)>4*l*j*U)
            if m:
                z=tight[m-1]
                check(10**7*2*(r*t*z-(l+h)*(j+k)*U)>6*(S*S+1774**2)**2*U)
            num+=1
    # Projecting the two bonds costs at most 2*eps in distance
    # to the opposite centre, so height >= -1/2-2*eps.
    check(F(S*S-1774**2,S*S+1774**2)<-F(1,2)-F(2,10**7))
    print("Margins passed for bond lengths in [1,1.0000001].")
    check(f.read()=='')
    print("Exact Taylor checks",len(cs),"grid points",len(pts),
          "same-side gaps",num,"mixed gaps",num)

if __name__=='__main__':
    with open(sys.argv[1]) as f:
        main(f)

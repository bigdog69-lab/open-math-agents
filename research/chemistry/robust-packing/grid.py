"""Produce rigorous circular separation lower bounds at radial grid points."""
from fractions import Fraction as Q
from math import factorial
from bisect import bisect_left
from itertools import product
import sys

T = 262144
S = 1024
U = 1 << 50

def check(cond):
    if not cond:
        raise ArithmeticError("grid check failed")

def atan(n):
    lo = sum(Q((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(16))
    return lo, lo+Q(1,33*n**33)

def table():
    a,b = atan(5)
    c,d = atan(239)
    low,high = Q(31415926,10**7),Q(31415927,10**7)
    check(low < 16*a-4*d < 16*b-4*c < high)
    # Ordered pair of labels obtained by flooring the longitudes.
    # If their circular separation is k, the true angle is at most k+1 ticks.
    # Bound -cos from above by the Taylor sum through degree 22.
    num,den = 2*high.numerator,T*high.denominator
    check((T//2-1)*num < low*den)
    scale = factorial(22)*den**22
    terms = [(-1)**j * (scale//(factorial(2*j)*den**(2*j))) for j in range(12)]
    neg = []
    for k in range(T//2-1):
        y = (num*(k+1))**2
        value = 0
        for z in reversed(terms):
            value = value*y+z
        neg.append(min(U,-(value*U//scale)))
    neg.extend([U,U])
    check(len(neg)==T//2+1 and min(neg)>=-U and neg==sorted(neg))
    return neg

def generate(f,P,length,unit,step):
    check(P in (1776,2240))
    check(unit>0 and unit<=length and 1000*length<=1001*unit)
    check(step>0 and P%step==0)
    check(Q(S*S-P*P,S*S+P*P)<Q(unit**2,2*length**2)-1)
    neg = table()
    def gap(n,d):
        # A pair requires n >= d*cos(angle). The negated cosine
        # table is rounded up, so the constraint becomes weaker.
        if n>=d:return 0
        if n< -d:return T//2+1
        return bisect_left(neg,-(U*n//d))

    # D=the square of the minimum separation, in integer length units.
    D=unit**2
    R=sorted({length,unit})
    print(T,P,step,length,unit,file=f)
    for p in range(0,P+1,step):
        l,h,z = S*S+p*p,S*S-p*p,2*S*p
        for q in range(0,p+1,step):
            m,j,w = S*S+q*q,S*S-q*q,2*S*q
            a=b=T//2+1
            for r,s in product(R,repeat=2):
                d=2*r*s*z*w
                n=(r*r+s*s-D)*l*m-2*r*s*h*j
                a=min(a,gap(n,d))
                for c in R:
                    n=(c*c+r*r+s*s-D)*l*m+2*c*(r*h*m+s*j*l)+2*r*s*h*j
                    b=min(b,gap(n,d))
            print(a,b,file=f)
    print('mesh',step,'ticks',T,'maximum bond',length,'unit',unit,
          'radial point pairs',(P//step+1)*(P//step+2)//2,flush=True)

if __name__=='__main__':
    with open(sys.argv[1],'w') as output:
        generate(output,*map(int,sys.argv[2:]))

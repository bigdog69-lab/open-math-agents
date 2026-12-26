"""Exact checks for the one-sphere estimates and the charge to each deficient site."""
from math import factorial
from fractions import Fraction as Q
from bisect import bisect_left
from pathlib import Path
from grid import S,T,U,check,table


def angle(deg,low,high):
    # Taylor enclosure, using the bounds for pi checked by table().
    a=Q(31415926*deg,180*10**7)
    b=Q(31415927*deg,180*10**7)
    def partial(x,n):
        return sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(n+1))
    check(Q(low)<partial(b,11)<partial(a,10)<Q(high))


def geometry():
    r=Q('1.001')
    l,h=Q('.4989'),Q('.501')
    check(1-r**2/2>l)
    def top(d):
        return 1-(d*d-(r-1)**2)/(2*r**2)
    def height(i):
        return Q(i*i-256**2,i*i+256**2)
    check(top(1)<h<height(444))
    check(height(442)<l)
    check(height(297)<Q('.149')<height(298))
    check(top(Q('1.306'))<Q('.149'))
    check(top(Q('1.12'))<Q('.375')<height(380))
    check(top(Q('1.042'))<height(420)<Q('.459'))
    d=Q('1.12')
    check((r*r+d*d-1)/(2*r*d)<Q('.562')<height(484))
    check(1-1/(2*d*d)<height(514))
    angle(70,'.342','.343')
    angle(71,'.325','.326')
    angle(72,'.309','.3091')
    angle(80,'.173','.174')
    # A ring of five around a shell direction would force five small arcs.
    check((h-l*l)/(1-h*h)<Q('.342'))
    check((l-h*h)/(1-l*l)>Q('.326'))
    check(l*l+(1-h*h)*Q('.173')>Q('.375'))
    # Common neighbours in the intersection of two thin shells.
    eps=Q('.001001')
    check((r*r-1)/2<eps)
    v,w=Q('.827'),Q('.868')
    check(v*v<1-(d/2+eps)**2 and w*w>r*r-(Q(1,2)-eps)**2)
    def sqdist(c):
        return (2*eps)**2+(w-v)**2+2*w*w*(1-c)
    check(sqdist(Q('.342'))<1)
    check(sqdist(Q('.173'))<Q('1.306')**2)
    # The radii squared of five common full neighbours lie between
    # 1-d^2/4 and R^2-d^2/4. Some cyclic gap is at least 72
    # degrees and some cyclic gap is at most 72 degrees.
    delta=Q('.002')
    check((r*r-1)/(2*v)<delta)
    dl,dh=Q('1.048'),Q('1.056')
    check(2*(1-(dl/2)**2)*(1-Q('.3091'))>r*r)
    check((2*eps)**2+delta**2+2*(r*r-(dh/2)**2)*(1-Q('.309'))<1)
    # Heights relative to the direction from the first site to the second.
    check(dl/(2*r)-eps>Q('.522')>height(456))
    check(dh/2+eps<Q('.530')<height(462))
    angle(40,'.766','.767')
    check(height(216)>Q('-.17'))
    check(1-Q('.530')**2>Q('.847')**2)
    check(1-Q('.562')**2>Q('.827')**2)
    check(1-Q('.17')**2>Q('.985')**2)
    check(Q('.827')*Q('.847')*Q('.766')>h)
    check(Q('.985')*Q('.847')*Q('.766')-Q('.17')*Q('.530')>h)
    # Nonconsecutive ring vertices are nonadjacent.
    check(2*v*v>r*r)


def charging():
    # A site of deficit one has t deficient neighbours of its own.
    def base(t):
        return max(Q(1,14),Q(4+min(t,4),60))
    for i in range(13):
        for j in range(13-i):
            if i+j<2:
                continue
            if j==0 and i>=10:
                # Within the shell, at least 3i incidences start on deficient sites.
                # At most 4(12-i) of these end on full sites.
                check(Q(4*i+3*i-4*(12-i),60)>=1)
                continue
            owed=1-i*base(0)-Q(3*j,5)
            if owed<=0:
                continue
            check((j==0 and 2<=i<=9) or (j==1 and 1<=i<=5))
            individual=owed/2+base(0) if j==0 else owed+base(0)
            check(individual<=Q(1,2))
            if j!=0 or i>=4:
                check(individual<=Q(3,7))
    for t in range(12):
        for c in range(1+min(5,11-t)):
            if c==5 and t<3:
                continue
            bill=(11-t-c)*base(t)+c*(Q(3,7) if c==5 else Q(1,2))
            check(bill<=Q(5,2))
    check(10*Q(3,5)==6)
    for d in range(3,13):
        check(12-d<=Q(7*d,2)-1)


def angular(neg,name,cap):
    # Unit directions of dot product at most cap/1000.
    def gap(n,d):
        if n>=d:return 0
        if n< -d:return T//2+1
        return bisect_left(neg,-(U*n//d))

    with Path(name).open('w') as f:
        print(T,2240,4,file=f)
        for p in range(0,2241,4):
            l,h,z=S*S+p*p,S*S-p*p,2*S*p
            for q in range(0,p+1,4):
                m,j,w=S*S+q*q,S*S-q*q,2*S*q
                print(gap(cap*l*m-1000*h*j,1000*z*w),file=f)


if __name__=='__main__':
    data=table()
    geometry()
    charging()
    print('Geometry and incidence inequalities verified.',flush=True)
    with open('cosines','w') as f:
        print(*data,file=f)
    angular(data,'ordinary',501)
    angular(data,'special',562)

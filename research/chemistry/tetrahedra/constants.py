"""Exact constants for the sharpened global edge bound.

Usage: python3 constants.py
The geometric subdivisions have their own verifier, edges.cpp.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt

if not __debug__:
    raise RuntimeError("enable assertions")

def det(a):
    (x,y,z),(s,t,u),(p,q,r)=a
    return x*(t*r-u*q)-y*(s*r-u*p)+z*(s*q-t*p)

def vertices():
    # Sort the signed offsets. Their maximum is nonnegative.
    A=((1,0,0),(0,0,-1),(-1,0,0),(-1,1,0),(0,-1,1),(1,1,1),(1,1,0))
    b=(1,1,0,0,0,1,Q(6,5))
    assert Q(4,3)<b[6]**2
    out=set()
    for ids in combinations(range(len(A)),3):
        d=det([A[i] for i in ids])
        if not d:
            continue
        x=tuple(Q(det([[b[i] if k==j else A[i][k] for k in range(3)]
                       for i in ids]),d) for j in range(3))
        if all(sum(a*v for a,v in zip(row,x))<=c for row,c in zip(A,b)):
            out.add(x)
    return sorted(out)

def cone_test():
    vs=vertices()
    assert len(vs)==10
    for x in vs:
        z=-sum(x)
        r2=Q(3,4)*(z*z+sum(t*t for t in x))
        h2=r2-z*z
        assert h2>=0
        if x==(0,-1,-1):
            assert z>0 and 8*h2==z*z
            u=0
        elif x==(1,-1,-1):
            assert z==1 and h2==2
            u=Q((4-z)**2,9)
        else:
            u=r2
        assert r2+Q(6,5)*u<=Q(9,2)
    print("Vertex-cone polytope:",len(vs),"vertices verified")

def bracket(q):
    n=10**16
    k=isqrt(q.numerator*n*n//q.denominator)
    l,h=Q(k,n),Q(k+1,n)
    assert 0<=l and l*l<=q<h*h
    return l,h

def atan(x):
    assert 0<x<1
    s=sum((-1)**n*x**(2*n+1)/(2*n+1) for n in range(60))
    return s,s+x**121/121

def constants():
    l,h=atan(Q(1,5))
    p,q=atan(Q(1,239))
    L,H=16*l-4*q,16*h-4*p
    assert Q('3.14159265358979')<L<H<Q('3.14159265358980')
    a,b=bracket(Q(1,2))
    assert Q('.70710678')<a<b<Q('.70710679')
    assert Q('.19591')<atan(a)[0]/H<atan(b)[1]/L<Q('.196')
    assert (2*Q('.28868'))**2*3>1
    assert Q('.183')**2*3*H**2<1
    assert Q('2.82842712')**2<8
    assert Q('.47140453')**2>Q(2,9)
    assert Q('.817')**2>Q(2,3)
    # Series coefficients of the second derivative at 0.
    assert (3*H*Q('.15'))**2<2
    assert Q('.15')/2>=Q('.075')
    assert Q('.15')*Q(5,6)/12>=Q('.0103')
    assert Q('.15')*(Q(1,9)+Q(1,6)+Q(3,8))/30>=Q('.0032')
    assert (6*Q('.19591')-1)/4>Q('.0438')
    # Root case coverage in the separate local proof.
    def A(t):
        return Q('.19591')-Q('.28868')*t+Q('.075')*t*t
    assert A(Q('.15'))>A(Q('.36'))
    assert 6*A(Q('.15'))>Q('.80409') and 8*A(Q('.36'))>Q('.80409')
    print("Root range: 132 cases cover all count triples")
    return Q('3.14159265358979'),bracket(Q(2))[0]

def mult():
    g=(1793,1753,1713,1480,1405,853)
    rad=(12,15,18,36,42,90)
    wt=(12,12,108,47,99,204)
    A=Q(2,9)*Q(11,5)
    w=[]
    for t,n in zip(rad,wt):
        a=1-A*Q(t,100)**2
        assert a>0
        w.append(n*bracket(1/a)[1])
    cost=[sum(w[i:]) for i in range(6)]
    def choices(i,remaining,expenditure):
        if i==6:
            yield expenditure,()
        else:
            for n in range(remaining//g[i]+1):
                for v,j in choices(i+1,remaining-n*g[i],expenditure+cost[i]*n):
                    yield v,(n,)+j
    vals=list(choices(0,10000,Q(0)))
    C,profile=max(vals)
    print("Multiplicity:",len(vals),"profiles, worst",profile)
    assert C<Q('3001.523')
    return Q('3001.523')

def result():
    cone_test()
    pi,s2=constants()
    C=mult()
    R=Q(95,1000)
    ell,S,Y=Q('1.23'),Q('1.66'),Q('.982')
    k2=Q(2,9)
    H=Q('.81649')
    assert H**2<Q(2,3) and 1<ell<2 and 2*R<Q(1,2)
    assert (4*R)**2*k2<H**2 and 4*R*R<Q(1,2) and (H*ell)**2>k2
    assert H/2>(S+1)*R and 1<S and k2*Q(9,10)**2<Y**2<S**2
    Ccharge=Q('4.76')
    I=k2*R*R*(6-R*(16+ell**3+Q(16,3)*Q('.9562')*Ccharge))
    b=6*s2*pi*I/C
    q=b/(1+b)
    print("Mean edge integral >=",I)
    print("Empty fraction >=",q)
    print("Floor in units of 10^-14:",q*10**14//1)
    assert q>Q(3557111410,10**14)
    assert 1-q<Q('0.999964429')
    assert q*1000>Q('3.0086004094e-5')*1182
    print("All constants passed")

if __name__=='__main__':
    result()

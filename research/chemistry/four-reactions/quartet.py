"""Rational sign check for the four rows with reactant 2Y producing X.
Python 3 and python-flint 0.9.0. Integer/rational polynomials only.
"""
from flint import fmpq as Q, fmpq_mpoly_ctx
if not __debug__:
    raise SystemExit("Keep assertions enabled.")
C=fmpq_mpoly_ctx.get(('u','w','z'))
u,w,z=C.gens()

def exact(P,B):
    A=P//B
    assert A*B==P
    return A

def transform(P,i,a,b,degree=None):
    """Substitute a/b in variable i and multiply by b^degree."""
    n=int(P.degrees()[i])
    if degree is None:
        degree=n
    assert degree>=n
    bins=[{} for _ in range(n+1)]
    for powers,c in P.terms():
        row=list(powers)
        j=row[i]
        row[i]=0
        bins[j][tuple(row)]=c
    return sum(C.from_dict(group)*a**i*b**(degree-i)
               for i,group in enumerate(bins) if group)

def parts(P,i):
    for j in range(int(P.degrees()[i])+1):
        yield C.from_dict({tuple(0 if a==i else b for a,b in enumerate(row)):co
                           for row,co in P.terms() if row[i]==j})

def derivative(e,side):
    H=1+e
    v=H+w
    k=e*u-(1-u)*w
    t=u*v
    D=t+H
    B=D-2*u
    T=1+2*k-t
    S=H**2-t-2*H*k
    A=H-t
    l0,l1=H-u,v*B
    R0,R1=H*(H-u),u**2*v*(v-1)
    n0=e*(H-u)
    n2=t*(D-2*v)*(v-1)
    a1=(D-u)*T*(v-1)
    N=n0+(a1-n2-n0)*z+n2*z*z
    R=(z-1)*(z*R1-R0)
    b=z*l1-l0
    L=((B+k)*v*z*N+b*(z*N.derivative(2)-2*N))*R-b*z*N*R.derivative(2)
    assert L.degrees()[2]==5
    if side==0:
        p=transform(L,2,l1+z*l0,(1+z)*l1)
    else:
        p=transform(L,2,R1+z*R0,(1+z)*R1)
    assert p.degrees()[2]==5
    # Factors forced by the endpoint values. All are strictly positive.
    for i,c in enumerate(parts(p,2)):
        if i<2: c=exact(c,T)
        if side or i==0: c=exact(c,A)
        if side and i>3: c=exact(c,S)
        yield i,c

def boxes(e):
    # The first boundary solves w(e+w)=e and the second w(e+2w)=eH.
    H=1+e
    a,b,c={Q(2):(73,74,131), Q(1):(61,62,79),
           Q(2,3):(54,55,60), Q(1,2):(50,50,50)}[e]
    a,b,c=Q(a,100),Q(b,100),Q(c,100)
    assert a*(e+a)<=e<=b*(e+b)
    assert c*(e+2*c)>=e*H
    # u lies between the stated lower bound and HS (S=0).
    HS=(H*(H+2*w),H+w+2*H*(e+w))
    yield 0,0,b,(w,e+w),HS
    if e>Q(1,2):
        assert e+a>1 and a>Q(1,2)
        yield 1,a,c,(2*w-1,e+w-1),HS

def check(e,side):
    H=1+e
    polys=list(derivative(e,side))
    for box,lo,hi,(Ln,Ld),(Un,Ud) in boxes(e):
        terms=0
        joint={}
        def positive(P):
            # Check on a slightly enlarged open interval, with endpoints
            # allowed whenever a constant coefficient is zero.
            nonlocal terms
            expanded=transform(P,1,lo+w*hi,1+w)
            assert expanded and min(expanded.coeffs())>0
            terms+=len(expanded)
        for i,p in polys:
            special=(e==2 and side==1 and box==0 and i in (2,3,4))
            if special and i==4:
                # Restore S, so all three powers share only the factor A.
                p*=9-u*(3+w)-6*(2*u-(1-u)*w)
            q=transform(p,0,Ln+u*Un,Ld+u*Ud,14 if special else None)
            if box:
                # 2w^2+ew-eH is negative on this region.
                den=e*H-2*w*w-e*w
                while q and not q%den:
                    q=exact(q,den)
            if special or (e==2 and i in (2,3)):
                # Split off the constant in the new u variable.
                a=q.subs({'u':0})
                q-=a
                if special:
                    joint[i]=a
                else:
                    positive(exact(a,(w*w+2*w-2)*(1 if box else -1)))
            positive(q)
        if joint:
            a,b,c=(joint[i] for i in (2,3,4))
            positive(exact(a,2-w*w-2*w))
            positive(c)
            positive(exact(4*a*c-b*b,2-w*w-2*w))
            assert not b%(2-w*w-2*w)
        print("quartet",e,"side",side,"region",box,"positive coefficients",terms)

if __name__=="__main__":
    for e in (Q(2),Q(1),Q(2,3),Q(1,2)):
        for side in (0,1):
            check(e,side)

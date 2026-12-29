"""Exact slope and equal-level checks for rows 91 through 96.
All numerical coefficients are rational. See quartet.py for the substitution
P -> denominator^degree * P(numerator/denominator) and exact division.
"""
from quartet import C, Q, u, w, z, parts, exact, transform

def positive(P,zeros=()):
    # Variables are positive except those in zeros which may vanish.
    assert P and min(P.coeffs())>0
    assert P(*[0 if i in zeros else 1 for i in range(3)])>0
    return len(P)

def ytest(a):
    k=Q(1,2)+w
    t=1+a*k+u
    A=1+t
    D=A+a
    N=A**2*z**2-2*t*D*z+a*(k*A+2*t)
    R=(z-1)*(A**2*D*z**2-a*t*(2*A+a)*z+a*a*t)
    L=4*t*((k*A+t)*N*R+k*A*z*(N.derivative(2)*R-N*R.derivative(2)))+A*N**3
    left=transform(L,2,a+D*z,D*(1+z))
    right=L.compose(u,w,1+z)
    return positive(left,(1,))+positive(right,(1,))

def xtest(a):
    k=w
    t=u
    A=1+t
    D=A+a
    B=t+k*A
    W=(z-1)*(t*A*z*z-t*a*z+D)
    V=B*z*z-k*D*z-1
    P=B**2*z**2*(W.derivative(2)*V-W*V.derivative(2))-t*t*V**3
    # 0 < k < 1/2, 0 < t-1-ak < 1
    low=transform(P.compose(1+a*w+u,w,z),1,w,2+2*w)
    low=transform(low,0,u,u+1)
    # t>2, (t-1)^2/(4 A^2) < k < 1/2
    t=2+u
    high=transform(P.compose(t,w,z),1,(t-1)**2+2*w*(t+1)**2,4*(t+1)**2*(1+w))
    total=0
    for F,b in ((low,1),(high,t)):
        total+=positive(F.compose(u,w,z+1))
        G=transform(F,2,z,z+b)
        total+=positive(transform(G,2,2*z,1+z))
        total+=positive(transform(G,2,2+8*z,1+z),(2,))
        total+=positive(G.compose(u,w,8+z),(2,))
    return total

def stable_y():
    # a=2, t>=1. Verify J_3 for y>2/D.
    t=1+u
    A=1+t
    D=A+2
    W=A**2*D*z**2-2*t*(2*A+2)*z+4*t
    r=2*t*D-A**2  # numerator over A^2
    j=exact(z**3*(A**2*z-r)*W.subs({'z':1})-(A**2-r)*W,z-1)
    p=transform(j,2,2+D*z,D)
    return positive(p,(0,))

def stable_x(lower):
    # u=t and w=c until the final substitutions.
    t=u
    c=w
    A=1+t
    D=A+2
    M=D-A*c
    N=c*(t*D*c-A)
    WW=(c*z-1)*(t*A*c**2*z**2-2*t*c*z+D)
    VV=(z-1)*(N*z+M)
    W=list(parts(WW,2))
    V=list(parts(VV,2))+[C.constant(0)]
    S=2*(1+z)
    p,q=(M*(1+z),N*z+M) if lower else (1+0*z,1+0*z)
    # Minus the divided difference at sum S, product p/q, times q^2.
    J=0
    for i in range(4):
        for r in range(i):
            F={1:q**2,2:q**2*S,3:q**2*S**2-p*q}[i-r]
            J-=(W[i]*V[r]-W[r]*V[i])*p**r*exact(F,q**r)
    L=4*c*c-c
    U=3+3*c-c*c
    R=transform(J,0,L+u*U,L*(1+u))
    B=transform(R,1,1+Q(32,25)*w,1+w)
    return positive(B,(1,))

if __name__=="__main__":
    for a in (Q(2),Q(1),Q(1,2),Q(1,4)):
        print("six",a,"x slope",xtest(a),"y slope",ytest(a))
    print("stable",stable_y(),stable_x(False),stable_x(True))

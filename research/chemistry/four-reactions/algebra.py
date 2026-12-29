"""Check the polynomial and rational identities in the note.
These checks do not replace its arguments for periodic orbits.
"""
from sympy import symbols, Poly, cancel, factor, Add, diff, Matrix, together
if not __debug__: raise SystemExit("Run with assertions.")
x,y,a,b,c,d,e,h,k,r,t,m,n,u,v,w,z=symbols("x y a b c d e h k r t m n u v w z")
def eq(left,right):
    v=cancel(together(left-right))
    assert v==0,factor(v)
def simple(P,Q):
    p=P.subs(y,0)
    b=diff(P,y)
    R=Q.subs(y,0)
    S=diff(Q,y)
    assert not (b.has(y) or S.has(y))
    D=p*S-b*R
    G=-diff(p,x)*b+p*diff(b,x)-k*S*b
    return D,G

def a1():
    C=a+b+e
    L=C*x-b
    S=1-h+h*x
    d=b+e-h*(a+e)
    D,F=simple(a*x*x+e*x-L*y,x-S*y)
    eq(D,x*(x-1)*(d-a*h*(x-1)))
    eq(F,a*C*x*x-2*a*b*x-e*b-k*S*L)
    eq(F/L**2,a/C-b*(a+e)*(b+e)/(C*L**2)-k*S/L)
    eq(F.subs(x,0),-b*(e-k*(1-h)))
    eq(F.subs(x,1),(a+e)*(a-b-k))
    eq(diff(-S/L,x),(C-h*(C-b))/L**2)
    print("A: cubic, damping and residues")
def b1():
    U=a+b
    D,F=simple(a*x*x+b-U*x*y,(U-c)*x*x+c-U*x*y)
    eq(D,U*x*(b-c)*(x*x-1))
    eq(F/D,(b/x+(a-k*U-b)*x/(x*x-1))/(b-c))
    print("B: two kernels")
def c1():
    A=a+b
    B=A*e+b*A
    L=A*x-b
    D,F=simple(a*x*x-L*y,(A+e)*x*x-(A*x+e)*y)
    eq(D,B*x*x*(x-1))
    R=a*(k*(A+e)-a+b)
    V=k*(b*A-a*e)-2*a*b
    W=k*b*e
    eq(-B*F/D,R/(x-1)+V/x+W/x**2)
    k0=(a-b)/(A+e)
    eq((V*b+2*W*A).subs(k,k0),-b*A*(b*A+(2*b-a)*e)/(A+e))
    print("C: pole decomposition and Hopf boundary")
def d1():
    A=a+1
    D,F=simple(a*x*x-(A*x-1)*y,x*x-y)
    eq(D,A*x*x*(x-1))
    eq(A*F/D,a*(a-1-k)/(x-1)+a*(k+2)/x-k/x**2)
    V=Matrix([u,v])
    J=Matrix([[a-1,-a],[2*k,-k]])
    Q=Matrix([a*u**2-A*u*v,k*u**2])
    det=lambda U,W:U[0]*W[1]-U[1]*W[0]
    eq(det(V,Q),u*(k*u*u-a*u*v+A*v*v))
    eq(det(J*V,Q),-k*A*u*(u-v)**2)
    # In the Abel equation, f and g are the radial and angular components.
    f0,f1,g0,g1,gp,R=symbols("f0 f1 g0 g1 gp R")
    rad=R/(1-R*g1/g0)
    ode=cancel(((rad*(f0+rad*f1)/(g0+rad*g1))-gp*rad**2)/(1+rad*g1/g0)**2)
    eq(Poly(ode,R).nth(3),g1*(f0*g1-f1*g0)/g0**3)
    w1,w2,w3,w4=symbols("w1 w2 w3 w4")
    log=lambda i,j:a+b*(i+j)+c*(i**2+i*j+j**2)
    eq(log(w4,w1)+log(w3,w2)-log(w4,w2)-log(w3,w1),c*(w4-w3)*(w1-w2))
    print("D: first strip and Abel coefficient")
def d2():
    A=1/(1-m-n)
    h=1-m
    k=m*n*A
    a=(m+n)*A
    # New coordinates s=(y-m*x)/h and x, in this order.
    s=symbols("s")
    P=a*x*x+(1-A*x)*y
    Q=k*(x*x-y)
    p=-A*m*h*s
    b=A*m*(s-m)
    C=h*s
    d=m-A*h*s
    e=A*n
    eq(((Q-m*P)/h).subs(y,h*s+m*x),p+b*x)
    eq(P.subs(y,h*s+m*x),C+d*x+e*x*x)
    N=b*d-2*e*p+b*diff(p,s)-p*diff(b,s)
    D=p*d*b-e*p*p-C*b*b
    N0=m*m*n+(-2*m*m-3*m*n+2*m+2*n)*s+(m-1)*s*s
    D0=s*s*(s-1)
    eq(N,A**2*m*N0)
    eq(D,A**3*m**2*n*h*D0)
    L=cancel(-((m+n)*N0*D0+m*(s-m)*(diff(N0,s)*D0-N0*diff(D0,s)))/s)
    p=Poly(L.subs(s,m+z),m,n,z)
    J=max(i+j for (i,j,r),coef in p.terms())
    assert J==6 and p.degree(z)==4
    M=(7+v)*(1+u)
    H=7+v
    B=(8+v)*(2+u)
    for U,V in [(w,1+w),(1+w,1)]:
        # B^6 V^4 L(m+U/V), m=M/B, n=H/B.
        phi=Poly(Add(*(coef*M**i*H**j*B**(J-i-j)*U**r*V**(4-r)
                        for (i,j,r),coef in p.terms())),u,v,w)
        assert min(phi.coeffs())>0 and phi.nth(0,0,0)>0
        print("D: shifted quartic",U,V,"terms",len(phi.terms()),"minimum",min(phi.coeffs()))
def e1():
    A=1+a
    D,F=simple(t*x*x-(t+A)*x+1+a*x*y,1-x*y)
    eq(D,t*x*(x-1)*(A/t-x))
    eq(F, a*(1+(k-t)*x*x))
    H=x*(x-1)*(r-x)/(x*x-c*c)
    v=x+c*c/x
    eq(H-H.subs(x,c*c/x),-(v*v-(r+1)*v+2*(r-c*c))/(x-c*c/x))
    eq(diff(H,x),-1-(r-c)*(c-1)/(2*(x-c)**2)+(c+1)*(c+r)/(2*(x+c)**2))
    print("E: equal damping levels and derivative")
s=symbols("s")
def check_strip(p,b,C,d,e,N,R):
    eq(N,b*d-2*e*p+b*diff(p,s)-p*diff(b,s))
    eq(R,p*d*b-e*p*p-C*b*b)
def fg_j():
    A=t+1
    D=c+1
    N=k*((c*A-t+1)*s+c*(k-A))
    R=-k**2*D**2*s*(s-1)*(s-c*(c+A)/D**2)
    check_strip(k*s,k*(c-D*s),s,-A,t,N,R)
    D=A+a
    N=k*((2*a*t+t*t-1-k*A*D)*s*s-a*(k*A+2*t))
    R=k*k*(s*s-1)*(a*a*t+D*(A-a*t)*s**2)
    check_strip(k*(a-D*s**2),k*A*s,1,-A*s,t,N,R)
    N=k*((A*A+2*e*t+e*k*A)*s*s+(A+e)*(k*A-2*t))
    R=-k**2*(s*s-1)*(A+e)*((A+e*t)*s*s-t*(A+e))
    check_strip(k*(A+e-e*s*s),-k*A*s,s*s,-A*s,t,N,R)
    print("F, G, J: three strips")
def h1():
    H=e+1
    D=t+H
    F=t*x*x+e*x-D*x*y+y*y
    G=k*(x-y*y)
    M=Matrix([F,G]).jacobian([x,y]).subs({x:1,y:1})
    eq(M.det(),k*(H-t))
    eq(M.trace()**2-4*M.det(),(t-1)**2-4*k*(e-k))
    N=2*t*s*s-(D+2*k)*s+e
    R=k*k*s*s*(s-1)*(H-t*s)
    check_strip(-k*s*s,k,s*s,e-D*s,t,k*N,R)
    eq(N.subs(k,(t-1)/2),(s-1)*(2*t*s-e))
    div=diff(F,x)+diff(G,y)-F/x-(v/y+t/k)*G
    eq(div/y,t*y-2*k+v*k-y/x-v*k*x/y**2)
    print("H: first coordinate and Dulac multiplier")
def h2():
    j=symbols("j")
    H=e+1
    t=h*j
    D=t+H
    U=1-1/j
    k=D-h-j
    F=t*x*x+e*x-D*x*y+y*y
    G=k*(x-y*y)
    p=t*s*s+(e-k/j)*s
    b=U*(H-h)/j-(D-2*h)*s
    N=b*k/j+2*k*p+b*diff(p,s)-p*diff(b,s)
    R=k*s*s*(s-U)*(t*t*s-H*(H-h))
    eq(e-k/j,U*(H-h))
    eq((F-G/j).subs(x,s+y/j),p+b*y)
    eq(G.subs(x,s+y/j),k*(s+y/j-y*y))
    eq(b.subs(s,U),-U*U*(D-h))
    check_strip(p,b,k*s,k/j,-k,N,R)
    eq(N.subs(s,0),e*U*(H-h)/j)
    eq(N.subs(s,U),U**2*(D-h)*(1+2*k-t))
    eq(diff(N,s,2)/2,t*(D-2*j))
    eq(H*(H-h)-h*h*j*(j-1),(H-t)*(H+t-h))
    # Dimensionless variables of quartet.py.
    B=D-2*h
    N0=e*(H-h)
    N2=t*(D-2*j)*(j-1)
    N1=(D-h)*(1+2*k-t)*(j-1)
    eq((j-1)*N.subs(s,U*z)/U**2,N0+(N1-N0-N2)*z+N2*z*z)
    eq(R.subs(s,U*z),k*U**3*z*z*(z-1)*(h*h*j*(j-1)*z-H*(H-h)))
    eq(b.subs(s,U*z),-U*(j*B*z-(H-h))/j)
    eq((1+2*k-t).subs(j,H+w),1-2*w+h*(e+w-1))
    eq((H*H-t-2*H*k).subs(j,H+w),H*(H+2*w)-h*(H+w+2*H*(e+w)))
    eq((2*w-1)*(H+w+2*H*(e+w))-H*(H+2*w)*(e+w-1),(e+2)*(2*w*w+e*w-e*H))
    print("H: both oblique coordinates and interval bounds")
def i1():
    A=t+1
    D=A+a
    W=(x-1)*(t*A*x**2-t*a*x+D)
    V=(t+k*A)*x*x-k*D*x-1
    F=t*x*x+1-A*x*y
    G=A*x*y-D*y+a
    D0,F0=simple(F,G)
    eq(D0,W)
    eq(F0,A*V)
    M=Matrix([F,k*G]).jacobian([x,y]).subs({x:1,y:1})
    eq(M.det(),k*(A*A-a*(t-1)))
    eq(M.trace()**2-4*M.det(),(t-1+k*a)**2-4*k*A*A)
    N=A*A*s*s-2*t*D*s+a*(k*A+2*t)
    P=A*A*D*s*s-a*t*(2*A+a)*s+a*a*t
    R=(s-1)*P
    check_strip(k*(a-D*s),k*A*s,1,-A*s,t,-k*N,k*k*R)
    eq(4*D*A*A-t*(2*A+a)**2,4*A*D-t*a*a)
    eq(P.subs(s,1),A*(A*A-a*(t-1)))
    r=2*t*D/A**2-1
    eq(N,A**2*(s-1)*(s-r)+a*A*(k-(t-1)/a))
    eq((s*(s-r)*P.subs(s,1)-(1-r)*P)/(s-1),(2*a*a*t+A*D*(t-1))*s+2*a*a*t*(A-a*t)/A**2)
    eq(D*s*N-R,(A*D*(1-t)-a*a*t)*s*s+a*k*A*D*s+a*a*t)
    M=D-A*c
    J=c*(t*D*c-A)
    k1=(t*c*c-1)/(c*M)
    eq(M*V.subs({x:c*z,k:k1}),(z-1)*(J*z+M))
    eq(c*M-3*(t*c*c-1),3+c*(1+a)-c*c-t*(4*c*c-c))
    print("I: two projections, trace, sign tests and equal levels")
def general():
    p,b,C,d,e,m,j,U,B,P=symbols("p b C d e M j U B P")
    # xdot=C+d*x+e*x^2, sdot=p+b*x, M'/M=-e/b.
    X=U/m-p/b
    result=m/b*((-e*m/b)*(p+b*X)*(X+p/b)+m*(C+d*X+e*X**2+(b*P-p*B)*(p+b*X)/b**2))
    eq(result,-m*m*(p*d*b-e*p*p-C*b*b)/b**3+m*(b*d-2*e*p+b*P-p*B)*U/b**2)
    # Inverse profile angles, j=profile slope, t=tanh(theta).
    v1=-1/(s*t+s)
    v2=-1/(s*t-s)
    ds=(v1-v2)/2
    eq(1/ds,-s*(1-t*t))
    eq((((v1+v2)/2-j)/ds-t)/(s*(1-t*t)),j-2*t/(s*(1-t*t)))
    # D and S for positive speeds a,b.
    pos,neg=symbols("pos neg")
    S=pos+neg
    D=(pos**2-neg**2)/2
    eq(S**2/4-D**2/S**2,pos*neg)
    eq((-1-h/pos+1-h/neg)/S,-h/(pos*neg))
    print("General strip, profile equations and speed identities")

if __name__=="__main__":
    for fn in (a1,b1,c1,d1,d2,e1,fg_j,h1,h2,i1,general):fn()

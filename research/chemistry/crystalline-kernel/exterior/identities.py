"""Optional audit of the exact exceptional configurations in exterior.pdf.
Python 3 with SymPy. No sampling or symbolic inequality solver.
"""
from sympy import Matrix, eye, expand, cancel, sqrt, simplify, Rational

t = sqrt(5)
phi = (1+t)/2
rho = sqrt(phi+2)
kappa = 1/t
alpha = (phi+1)/(rho*sqrt(3))
eta = (phi-1)/(rho*sqrt(3))
q = alpha-2*eta
beta = t/3


def check(expr):
    if isinstance(expr, Matrix):
        for entry in expr:
            check(entry)
    else:
        val = simplify(cancel(expand(expr)))
        if val != 0:
            raise ArithmeticError(val)


def rot(v):
    # v is rho times a unit vertex. sin(72 degrees) is rho/2.
    x, y, z = v
    skew = Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])
    c = (t-1)/4
    return ((1-c)*v*v.T/(phi+2) + c*eye(3) + skew/2).applyfunc(simplify)


v = [Matrix(a) for a in ((0,1,phi), (phi,0,1), (1,phi,0))]
u = Matrix([1,1,1])/sqrt(3)
A = rot(v[0])
v.append((A*v[2]).applyfunc(simplify))
R = [rot(x) for x in v]
w = [(R[(i+2)%3]*u).applyfunc(simplify) for i in range(3)]
C = R[3]
v = [x/rho for x in v]
check(alpha**2-(1+2*kappa)/3)
check((alpha-eta)**2-(1-alpha**2))
check(q**2-2*alpha*q-1+2*beta)
check(2*(1-alpha*q)-phi*(1-q*q))
check(3*(1-beta)*phi*phi-2)
for i in range(3):
    check(v[i].dot(u)-alpha)
    check(w[i].dot(u)-beta)
    check(v[i].dot(v[(i+1)%3])-kappa)
    check(R[i]*v[(i+1)%3]-v[(i+2)%3])
    check(w[i].dot(v[(i+1)%3])-alpha)
    check(w[i].dot(v[(i+2)%3])-alpha)
check(v[3].dot(u)-eta)
check(A*R[1]-Matrix([[0,0,1],[1,0,0],[0,1,0]]))
check(u+A*A*(w[0]-u)-q*v[2])
check(u+A.T*A.T*(w[0]-u)-q*v[1])
check(u+C*(w[0]-u)-q*v[1])
check(u+C.T*(w[2]-u)-q*v[1])
for G, i, d, e in [(A, 0, 1-beta, 0), (C, 2, Rational(2, 3), alpha+eta)]:
    a = u-G*u
    b = G*v[i]
    check(a.dot(a)-2*d)
    check(a.dot(b)+e)
    check(a.dot(w[2])-phi*d)
    check(b.dot(w[2])-alpha+phi*e)
print("PASS  Exact exceptional-case identities")

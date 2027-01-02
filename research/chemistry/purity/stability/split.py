"""Exact split, rotation, insertion and transfer tests on small complex examples.

Run with Python 3.10+ alongside car.py. No external packages. Scalars in the
exterior algebra are Gaussian integers, with a single real denominator
cleared per homogeneous identity. These checks do not prove uniform estimates.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random

from car import bits, cross, subsets, sign


@dataclass(frozen=True, slots=True)
class Z:
    x: int = 0
    y: int = 0

    def __add__(self, b):
        return Z(self.x+b.x, self.y+b.y)

    def __mul__(self, b):
        if isinstance(b, int):
            return Z(b*self.x, b*self.y)
        return Z(self.x*b.x-self.y*b.y, self.x*b.y+self.y*b.x)

    def bar(self):
        return Z(self.x, -self.y)

    def square(self):
        return self.x*self.x + self.y*self.y

    def __bool__(self):
        return self.x != 0 or self.y != 0


def check(a, b, label):
    if a != b:
        raise ValueError(label, a, b)


def random_form(rng, d, n):
    a = {}
    for i in combinations(range(d), n):
        z = Z(rng.randint(-3, 3), rng.randint(-3, 3))
        if z:
            a[sum(1 << j for j in i)] = z
    return a or {2**n - 1: Z(1)}


def add(a, i, z):
    z = a.get(i, Z()) + z
    if z:
        a[i] = z
    else:
        a.pop(i, None)


def linear(*terms):
    a = {}
    for c, x in terms:
        for i, z in x.items():
            add(a, i, z*c)
    return a


def norm(x):
    return sum(z.square() for z in x.values())


def inner(x, y):
    return sum((z.bar()*y[i] for i, z in x.items() if i in y), Z())


def shift(x, d):
    return {i << d: z for i, z in x.items()}


def wedge(x, y):
    a = {}
    for i, z in x.items():
        for j, u in y.items():
            if not i & j:
                add(a, i|j, z*u*cross(i, j))
    return a


def remove(x, y):
    a = {}
    for i, z in x.items():
        v = z.bar()
        for j, u in y.items():
            if i & j == i:
                add(a, i^j, v*u*cross(i, i^j))
    return a


def Q(w, x):
    return wedge(w, remove(w, x))


def J(w, x):
    return linear((1, remove(w, wedge(w, x))), (-1, Q(w, x)))


def lift(x, column):
    # Exterior action of a one-particle matrix, given its columns.
    y = {}
    cache = {}
    for i, z in x.items():
        a = {0: z}
        for b in bits(i):
            if b not in cache:
                cache[b] = column(b)
            a = wedge(a, cache[b])
        for j, v in a.items():
            add(y, j, v)
    return y


def block(x, r):
    # One block of the unweighted split, with signed row and column masks.
    return {(i, i^a): z*cross(i, i^a)
            for a, z in x.items() for i in subsets(a) if i.bit_count() == r}


def gram(a, weight=lambda j: 1):
    columns = {}
    for (i, j), z in a.items():
        columns.setdefault(j, []).append((i,z))
    g = {}
    for j, entries in columns.items():
        w = weight(j)
        if w:
            for i,z in entries:
                for k,v in entries:
                    add(g, (i,k), z*v.bar()*w)
    return g


def fourth(x, d):
    mask = 2**d - 1
    return norm(gram({(i & mask, i >> d): z for i,z in x.items()}))


def rotation_test(y, d):
    # Independent implementation of the signed swap on four blocks.
    mask = 2**d - 1
    total = Z()
    for i, z in y.items():
        l,r = i & mask, i >> d
        for j, u in y.items():
            m,s = j & mask, j >> d
            a,b = l|(s << d), m|(r << d)
            if a in y and b in y:
                e = (r.bit_count()+s.bit_count())*m.bit_count()
                e += s.bit_count()*(r.bit_count()+1)
                total = total + (y[a]*y[b]).bar()*z*u*sign(e)
    check(total, Z(fourth(y,d)), 'rotation on homogeneous matrices')


def split_pairs(x, w, d, P, R):
    # p=P/c, q=R/c, c^4=N. On homogeneous degree n, Dtilde=c^n D.
    # The scaled defect is N*omega. Pair vectors need not be normalized.
    N = P**4 + R**4
    def D(y):
        return lift(y, lambda i: {i: Z(P), i << d: Z(R)})
    def defect(A):
        return lambda y: linear((N,wedge(w,A(y))), (-P**2,A(wedge(w,y))))
    def delta(A):
        return lambda y: linear((N,Q(w,A(y))), (-P**4,A(Q(w,y))))
    omega = linear((N,w), (-P**2,D(w)))
    check(remove(w,D(x)), linear((P**2, D(remove(w,x)))), 'left pair removal')
    check(delta(D)(x), linear((P**2,defect(D)(remove(w,x)))), 'occupation defect')
    cr = linear((1,delta(defect(D))(x)), (-1,defect(delta(D))(x)))
    cj = linear((N**2,wedge(w,J(w,D(x)))), (-P**6,D(wedge(w,J(w,x)))))
    check(cr, cj, 'occupation and creation commutator')
    y, A = D(x), D
    for j in range(3):
        check(A(x), y, 'iterated creation defect')
        rotation_test(y, d)
        y, A = wedge(omega,y), defect(A)
    # Cross form and both adjoint projection identities.
    B = linear((1, lift(w, lambda i: {i: Z(1), i << d: Z(1)})),
               (-1,w), (-1,shift(w,d)))
    for s in [-1,1]:
        def project(i):
            j,h = divmod(i.bit_length()-1,d)
            b = 1 << h
            return ({b: Z(P)}, {b << d: Z(s*R)},
                    {b << d: Z(P)}, {b: Z(-s*R)})[j]
        def rotate(i):
            return ({i: Z(P**2), i << d: Z(s*R**2)} if i < 2**d
                    else {i: Z(P**2), i >> d: Z(-s*R**2)})
        for copy in range(2):
            v = lift(shift(omega, 2*d*copy), project)
            u = linear((N,B),(1,lift(B,rotate)))
            check(linear((2,v)), linear((sign(1+copy)*s*R**2,u)),
                  'projection onto cross pairs')
        xx = wedge(x, shift(x, d))
        check(inner(xx,lift(xx,rotate)), Z(fourth(D(x), d)), 'weighted split rotation')

def transfer(x, w, d, n):
    E = sum(1 << i for i in range(0,d,2))
    def nr(i):
        return (i & E).bit_count()
    def C(g, down):
        y = {}
        for (i,j),z in g.items():
            choices = (i & j) if down else ~(i | j)
            for b in bits(choices & E):
                add(y, (i^b,j^b), z*(cross(b,i)*cross(b,j)))
        return y
    blocks = [block(x, r) for r in range(n+1)]
    v = [gram(a) for a in blocks]
    for r in range(n+1):
        check(norm(v[r]), norm(v[n-r]), 'complementary cuts')
        check(norm(C(v[r],False))-norm(C(v[r],True)),
              sum((E.bit_count()-nr(i)-nr(j))*z.square()
                  for (i,j),z in v[r].items()), 'compressed commutator')
        if r < n:
            check(C(v[r+1],True), gram(blocks[r],nr), 'compressed count')
        if r+2 <= n:
            left, right = {}, {}
            for (i,j),z in blocks[r+2].items():
                for b,u in remove(w,{i:z}).items():
                    add(left, (b,j), u)
            for (i,j),z in blocks[r].items():
                for b,u in remove(w,{j:z}).items():
                    add(right, (i,b), u)
            check(left, right, 'pair transfer')
            check(right, block(remove(w,x),r), 'pair contraction')
            a = n-r
            check(F((r+2)**2*comb(n,r+2), a*a*comb(n,r)),
                  F((r+2)*(a-1),(r+1)*a), 'normalization')
    # Directional derivatives of the quartics, tested by exact interpolation.
    y = {i: Z(z.y, 2*z.x+z.y) for i,z in x.items()}
    for r in range(1,n):
        def quartic(t):
            return norm(gram(block(linear((1,x),(t,y)),r)))
        diff12 = quartic(-2)-8*quartic(-1)+8*quartic(1)-quartic(2)
        if r == 1:
            z = {}
            for (i,j),q in v[1].items():
                for h,u in wedge({i:q}, remove({j:Z(1)},x)).items():
                    add(z,h,u)
            check(diff12, 48*inner(y,z).x, 'one-body derivative')
        a = blocks[r]
        u = {}
        for (i,j),q in block(y,r).items():
            for (s,t),p in a.items():
                if t==j:
                    add(u,(i,s),q*p.bar())
        check(diff12,48*inner(u,v[r]).x, 'fourth-norm derivative')
    return [F(norm(g),norm(x)**2) for g in v]


def many(p):
    n = len(p)-1
    def H(t):
        return sum(y*t**j*(1-t)**(n-j) for j,y in enumerate(p))
    for t in [F(1,2),F(1,7),F(5,12)]:
        x, prod = t, F(1)
        for m in range(1,7):
            prod *= H(2*x-x*x)
            x *= 1-t
            if not m % 2 and H(t)**(4*m) > prod:
                raise ValueError('many-copy inequality', t, m, p)


def run():
    rng = Random(6291211)
    counts = [0,0,0]
    for d,n in [(3,2),(4,1),(4,2),(4,3),(5,3),(5,4),(6,4),(7,5),(8,6)]:
        w = random_form(rng,d,2)
        x = random_form(rng,d,n)
        if d <= 5:
            for P,R in ((1,1),(1,2),(3,1)):
                split_pairs(x,w,d,P,R)
                counts[0] += 1
        many(transfer(x,w,d,n))
        counts[1] += n+1
        counts[2] += 9
    print(f'{counts[0]} weighted split tests, both rotations, defects and projections. PASS')
    print(f'{counts[1]} cuts, compressed counts, pair identities and derivatives where defined. PASS')
    print(f'{counts[2]} rational many-copy comparisons on the same states. PASS')

if __name__ == '__main__':
    run()

"""Exhaustive small-sector checks for the coefficient algebra.

Python 3.10+, standard library. All arithmetic is integer arithmetic.
The monomial labels are the occupied bits of a 2d-bit mask. The first d
bits represent creations and the last d removals, in increasing order.
The action is built from single-coordinate insertions and deletions.
"""
from functools import cache

def bits(s):
    while s:
        yield s & -s
        s &= s - 1

def subsets(mask):
    s = mask
    while True:
        yield s
        if s == 0:
            return
        s = (s - 1) & mask

def sign(k):
    return 1 - 2*(k & 1)

def cross(u, v):
    return sign(sum((v & (i - 1)).bit_count() for i in bits(u)))

def check(d):
    r = 1 << d
    rows = range(r)
    labels = range(r*r)
    def dual(t):
        return ((t % r) << d) | (t >> d)
    def action(v, x):
        # Unit basis vectors are signed by a one-based output index.
        s = 1
        for i in reversed(tuple(bits(v))):
            create = i < r
            j = i if create else i >> d
            if bool(x & j) == create:
                return 0
            s *= sign((x & (j-1)).bit_count())
            x ^= j
        return s*(x+1)
    ops = [tuple(action(v, x) for x in rows) for v in labels]
    def add(total, c, u, v):
        A = ops[u]
        for i, x in enumerate(ops[v]):
            if x:
                total[i] += c*(A[abs(x)-1] if x>0 else -A[-x-1])
    # For all expressions below, each term on a basis state has
    # either zero output or the same target mask x XOR (v XOR u)_low
    # XOR (v XOR u)_high. Thus adding signed output indices is exact.
    @cache
    def diff(v, I):
        return cross(I,v^I)
    @cache
    def sharp(v):
        # Reverse the full ordered list, then exchange the two blocks.
        a,b = (v%r).bit_count(), (v>>d).bit_count()
        return sign(a*(a-1)//2 + b*(b-1)//2)
    @cache
    def order(I):
        # I* is taken in the original deletion order.
        return sign((I%r).bit_count()*(I>>d).bit_count())
    for v in labels:
        a = v.bit_count()
        lhs = [t*(v%r).bit_count() for t in ops[v]]
        for i in bits(v%r):
            add(lhs, -diff(v,i), i, v^i)
        if any(lhs):
            raise ValueError(('Euler',d,v))
        for u in labels:
            b = u.bit_count()
            rev = [0]*r
            fwd = [0]*r
            inv = [0]*r
            add(rev, -1,v,u)
            add(fwd, -1,v,u)
            if not (v & u):
                add(inv, -cross(v,u),v|u,0)
            for I in subsets(v & dual(u)):
                J = dual(I)
                h = I.bit_count()
                p,q = v^I,u^J
                c = diff(v,I)*diff(u,J)*order(I)*sign(h*(h-1)//2)
                add(rev,c*sign((a-h)*b),q,p)
                if I % r == 0:
                    e = c*sign(h*(a-h))
                    if not (p & q):
                        add(fwd,e*cross(p,q),p|q,0)
                    add(inv,e*sign(h),p,q)
            if any(rev+fwd+inv):
                raise ValueError(('exchange or normal ordering',d,v,u,rev,fwd,inv))
            if a == b:
                # Polarized adjoint identity with two arbitrary equal degrees.
                rem = [0]*r
                add(rem,-sharp(u),v,dual(u))
                for I in subsets(v & u):
                    p,q = v^I,u^I
                    c = sign(a-I.bit_count())*diff(v,I)*diff(u,I)*sharp(q)
                    add(rem,c,dual(q),p)
                if any(rem):
                    raise ValueError(('adjoint',d,v,u,rem))
    print(f'{d} modes: {len(labels)**2} ordered pairs of normal monomials, {r} Fock inputs each. PASS')

if __name__ == '__main__':
    for modes in (1,2,3,4):
        check(modes)

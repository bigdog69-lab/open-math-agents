"""A second implementation of Section 9 of TwoEllipsoids.pdf.

Most quantities use integer units of 1/N. Ratios of two integers
of the same scale are dimensionless. In particular g/r and G/l
below bound the area factor in real units. No imported code from
the other check. Run with Python 3.10+ and assertions enabled.
"""
from math import isqrt
from collections import Counter

if not __debug__:
    raise ValueError("Keep assertions enabled")

N = 10**8
H = 67936000
total = 271800000
trials = (H, 54000000, 35000000, 24000000, 60000000, 47500000, 42500000,
          64500000, 71500000, 57000000, 62000000, 30000000, 20000000,
          15000000, 75000000, 52000000)


def up(x, y):
    assert x >= 0 and y > 0
    return (x+y-1)//y


def width(a, A, t):
    assert A >= a > t > 0

    def f(z):
        return isqrt(z*z-t*t)*N*N//(z*z)

    lower = min(f(a), f(A))
    if a*a >= 2*t*t:
        upper = up((isqrt(a*a-t*t)+1)*N*N, a*a)
    elif A*A <= 2*t*t:
        upper = up((isqrt(A*A-t*t)+1)*N*N, A*A)
    else:
        upper = up(N*N, 2*t)
    assert 0 < lower <= upper
    return lower, upper


def cover(m, g, r):
    # m/N bounds the squared minimum below, g/r bounds area below.
    return 2*m > N or (4*m-N)*N*g*g > m*m*r*r


def row(a, A, b, B, c, e, r, u, v, g):
    if 2*g <= r:
        return False
    # Failure of covering forces s < bound/N. The last trial always passes.
    steps = (251, 254, 257, 261, 265, 269, 274, 280, 290, 300, 320,
             350, 400, 490, 501)
    bound = next(j*N//1000 for j in steps if cover(j*N//1000, g, r))
    if u+v >= bound:
        return False
    X = isqrt((bound-v)*N*N//u)+1
    Y = isqrt((bound-u)*N*N//v)+1
    W = up(bound*N, 2*isqrt(u*v))
    assert min(X, Y, W) >= N
    # For y/x >= 1 use a*(Y/N)+b, otherwise a+b*(X/N).
    z = up(max(A*Y+B*N, A*N+B*X), N)
    if z*r >= N*N:
        return False
    R = isqrt(N**4-z*z*r*r)
    # |p-q| >= R/(r W) in real units. Both R and r W have scale N^2.
    for eps in (7500000, 5000000, 3000000, 10000000, 15000000, 18000000,
                1500000):
        h = N//2+eps
        if min(c, e) <= h:
            continue
        if R*eps > r*W*N:
            return True

        def span(a, c, x, s):
            return a*isqrt((c*x)**2-(s*N)**2)//(x*x)

        left = sum(min(span(a,c,N,s), span(a,c,X,s))
                   + min(span(b,e,N,s), span(b,e,Y,s)) for s in [h, N-h])
        if (2*N-left)*r*W < 2*R*eps:
            return True
    return False


def test(a, A, b, B, l, r, t):
    if a <= t or b <= 2*H-t:
        return None
    c,C = width(a,A,t)
    e,E = width(b,B,2*H-t)
    u = (c*c*N*N + 2*c*e*b*l)//(4*N**3)
    v = (e*e*N*N + 2*c*e*a*l)//(4*N**3)
    # First enclose (1/L) * sqrt(det M) and only then divide by 1/L.
    g = ((a*c*c+b*e*e)*l + c*e*N*N)//(4*N**3)
    G = up((A*C*C+B*E*E)*r + C*E*N*N, 4*N**3)
    m = u+v
    assert 0 < g <= G and 0 < min(u, v)
    if cover(m,g,r):
        return "rounding"
    if G*N < m*l:
        f = m*l
        # The subtracted quotient is rounded up by floor plus one.
        k = isqrt(N*N-(G*N*N)**2//(f*f)-1)
        if 2*k > N or (9*m > 4*N and 2*m*(N-k)*(N+k)**2 > N**4):
            return "angle"
    if 5*r < N and row(a,A,b,B,c,e,r,u,v,g):
        return "row"
    return None


def run():
    counts = Counter()
    assert 4*86602000**2 < 3*N*N and 3*57800000**2 > N*N
    work = [(86602000, 135900000, 86602000, 185200000, 0, 57800000)]
    while work:
        a,A,b,B,l,r = work.pop()
        b = max(a,b)
        B = min(B,total-a)
        A = min(A,B,total-b)
        if a > A or b > B or 4*a*b*l*l > N**4:
            counts["empty"] += 1
            continue
        r = min(r,isqrt(N**4//(4*a*b))+1)
        assert 0 <= l <= r and r > 0
        if B <= 91100000 and 224*l >= 100*N and 196*r <= 100*N:
            counts["adjacent"] += 1
            continue
        for t in trials:
            label = test(a,A,b,B,l,r,t)
            if label:
                counts[label] += 1
                break
        else:
            side,i = max((d,i) for i,d in enumerate((A-a,B-b,r-l)))
            assert side > 5000, ("unresolved",a,A,b,B,l,r)
            box = [a,A,b,B,l,r]
            h = (box[2*i]+box[2*i+1])//2
            for j in (0,1):
                new = box.copy()
                new[2*i+j] = h
                work.append(new)
            counts["splits"] += 1
    assert sum(counts.values()) == 2*counts["splits"]+1
    print("PASS. Integer implementation.")
    for key in sorted(counts):
        print(key, counts[key])


if __name__ == "__main__":
    run()

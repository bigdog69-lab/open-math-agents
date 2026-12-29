"""Validate a CS16 entropy certificate by integer bounds on a Taylor flow.

Python 3.10+ with no external dependencies. All proof computations are on
integers. The paper states the estimates and the covering argument.
"""
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

S = 10**36
D = 30
# Columns below are the coordinate unit vectors at the working scale.
I = [(S,0,0),(0,S,0),(0,0,S)]


def up(a, b):
    return -(-a//b)


def norm(x):
    return max(map(abs,x))


def radii(cols):
    return tuple(sum(map(abs,r)) for r in zip(*cols))


def poly(c, h):
    # Columns of the derivative matrix start at the standard basis.
    # The constants and the three columns are all scaled by S.
    A = [c]
    B = [[v] for v in I]
    for n in range(D):
        scale = S*S*(n+1)
        X,Y,Z = A[n]
        u = v = 0
        for i, (x,y,z) in enumerate(A):
            b = A[n-i][1]
            u += x*b
            v += z*b
        inflow = 7*(S*S//25) if n == 0 else 0
        next_c = (h*(inflow-u+v)//scale,h*(u-S*Y)//scale,h*(S*Z-v)//scale)
        derivatives = []
        for col in B:
            u = v = 0
            for i, (x,y,z) in enumerate(A):
                a,b,d = col[n-i]
                u += x*b+y*a
                v += z*b+y*d
            a,b,d = col[n]
            derivatives.append((h*(v-u)//scale,h*(u-S*b)//scale,h*(S*d-v)//scale))
        A.append(next_c)
        for col,g in zip(B, derivatives):
            col.append(g)
        # This guard only rejects steps.
        if norm(next_c) > 100*S:
            return
    return A,B


def advance(c, cols, h):
    # A local affine approximation is evaluated for every start in a cube
    # of radius r. Use a uniform bound on its differential equation defect.
    r = max(radii(cols))
    data = poly(c, h)
    if data is None:
        return
    A,B = data
    a = list(map(norm,A))
    b = [up(r*sum(map(norm,vs)), S) for vs in zip(*B)]
    variation = sum(b)
    tail = S*(a[D]+b[D]) + 2*variation**2
    acc = lin = 0
    for i in range(D+1):
        acc += a[D-i]
        lin += b[D-i]
        tail += 2*(a[i]*(acc+lin) + b[i]*acc)
    rounding = up(D*(D+1)*(S+3*r), 2*S)
    defect = rounding + up(h*tail, S*S)
    err = 3*defect
    tube = sum(a[1:])+variation+err
    L = max(4*(a[0]+tube), S+2*(a[0]+tube))
    if 2*h*L > 3*S*S:
        return
    # For a Lipschitz constant h L <= 3/2, the integral Gronwall factor
    # is at most (exp(3/2)-1)/(3/2) < 3. The bound closes by continuation.
    end = tuple(map(sum,zip(*A)))
    (p,q,r),(i,j,k),(a,b,d) = [tuple(map(sum,zip(*col))) for col in B]
    out = [((p*x+i*y+a*z)//S, (q*x+j*y+b*z)//S, (r*x+k*y+d*z)//S)
           for x,y,z in cols]
    # Each floor operation contributes less than a unit in each coordinate.
    E = err+len(cols)
    out.extend(((E,0,0),(0,E,0),(0,0,E)))
    return end,out,tube,err

def project(c, cols, t, last):
    # Work in a short, two-sided time window about the arrival estimate.
    x,y,z = c
    rx,ry,rz = radii(cols)
    assert 0 < x < 3*S//5 and 0 < z < S//4
    r = max(rx,ry+abs(y-S),rz)
    eta = up(2*S*(ry+abs(y-S)), S-x)+1
    q = r+2*eta
    assert q < S//100 and eta < last
    assert 8*S < t-eta and t+eta < 17*S
    # In this tube the speed is < 2 and y' < -(1-x)/2.
    # The ratio of the first two velocities at (x,1,z) is a/b.
    a,b = x-z-7*S//25, S-x
    m = x-a*(y-S)//b
    out = [(i-a*j//b,k) for i,j,k in cols]
    ex = 1+len(cols)+up(3*(b+abs(a))*q*eta, b*S)
    ez = up((z+q)*q*eta, S*S)
    out.extend(((ex,0),(0,ez)))
    return (m,z),out,eta


def flight(box):
    x,z,u,w,v,time = box
    c = (x,S,z)
    cols = [(u,0,w),(v,0,0)]
    assert 0 < x-abs(u)-v and x+abs(u)+v < S and z>w>0 and v>0
    t = steps = 0
    stages = []
    while t < time:
        # Nominal step. Acceptance, including the Gronwall test, is exact.
        h = min(S*S//(4*max(S,norm(c))),time-t)
        if h < time-t < 3*h//2:
            h = (time-t)//2
        while True:
            assert h > S//10**7 and steps < 4000
            data = advance(c, cols, h)
            if data:
                end,out,tube,err = data
                X,Y,Z = c
                # A hit is possible only if the y tube includes 1.
                if abs(Y-S) > tube or abs(X-S) > tube:
                    break
            h //= 2
        if abs(Y-S) <= tube:
            direction = 1 if X>S else -1
            if not stages or direction != stages[-1]:
                stages.append(direction)
        c,cols,t,steps = end,out,t+h,steps+1
    assert stages == [-1,1,-1] and X+tube < S
    center, out, eta = project(c,cols,time,h)
    return center,out,eta,steps


def cover(center,cols,target):
    x,z,u,w,v,t = target
    a,b = center
    # Heights in the sheared target. The inequality is uniform over the image.
    height = abs(w*(a-x)-u*(b-z))+sum(abs(w*dx-u*dz) for dx,dz in cols)
    # On each of the two exit faces the first coefficient is fixed to +1 or -1.
    span = abs(cols[0][1])-abs(b-z)-sum(abs(dz) for _,dz in cols[1:])
    return height,w*v,span,w

def read(filename):
    doc = json.loads(filename.read_text())
    assert doc["system"] == "CS16" and doc["section"] == {"y":1, "direction":-1}
    assert all(type(k) is int for k in doc["section"].values())
    d = doc["denominator"]
    assert type(d) is int and 0 < d <= S and S%d == 0
    n = len(doc["boxes"])
    assert 2 <= n <= 100
    boxes = []
    for obj in doc["boxes"]:
        x,z = obj["center"]
        u,w = obj["exit"]
        v,b = obj["entry"]
        row = (x,z,u,w,v,obj["time"])
        assert all(type(k) is int for k in row+(b,))
        assert b == 0 and w > 0 and v > 0 and 8*d < row[-1] < 17*d
        assert x > abs(u)+v and 2*(x+abs(u)+v)<d and z>w
        for X,Z,U,W,V,T in boxes:
            assert abs(z*(S//d)-Z) > w*(S//d)+W
        boxes.append(tuple(k*(S//d) for k in row))
    # The graph consists of a loop at 0 and a cycle through all vertices.
    edges = [[0,n-1]] + [[i-1] for i in range(1,n)]
    P = doc["transition"]
    assert P == [[int(j in e) for j in range(n)] for e in edges]
    assert all(type(v) is int for row in P for v in row)
    return boxes, edges


def weights():
    # Lower bounds on the two exponential weights by odd Taylor sums.
    from fractions import Fraction
    from math import factorial
    s = Fraction(689, 100000)
    def lower(t):
        return sum((-s*t)**k/factorial(k) for k in range(16))
    return lower(Fraction(1251,100))+lower(Fraction(723,2))


def verify(filename):
    boxes,links = read(filename)
    print(len(boxes), "pairwise disjoint boxes on y=1, crossing downwards.")
    count = steps = total = 0
    W = 10**6
    max_height, min_exit = 0, 1000*W
    for i,box in enumerate(boxes):
        c,cols,eta,n = flight(box)
        bound = box[-1]+eta
        if i==0:
            assert 100*bound < 1251*S
        total += bound
        steps += n
        for j in links[i]:
            a,b,p,q = cover(c,cols,boxes[j])
            assert a < b and p > q, (i,j)
            height = up(W*a,b)
            reach = W*p//q
            max_height,min_exit = max(max_height,height),min(min_exit,reach)
            print(f"{i:2} -> {j:2}   height <= {height:5}/1000000   "
                  f"reach >= {reach}/1000000   time <= {up(W*bound,S)}/1000000")
            count += 1
    assert 2*total < 723*S
    mass = weights()
    assert mass>1
    print("All",count,"coverings passed in",steps,"validated steps.")
    print("Maximum normalized height <=", max_height, "/ 1000000")
    print("Minimum normalized reach >=", min_exit, "/ 1000000")
    print("Full circuit time <=",up(W*total,S),"/ 1000000")
    print("Sum of weights >=", W*mass.numerator//mass.denominator,"/ 1000000")
    print("PASS. The accompanying argument gives time-one entropy >= 0.00689.")


if __name__ == '__main__':
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python3 verify.py [answer.json]")
    path = Path(sys.argv[1]) if len(sys.argv)==2 else Path(__file__).with_name("answer.json")
    verify(path)

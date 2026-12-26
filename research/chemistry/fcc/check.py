"""Exact regression tests for the half-level proof. Python 3.10+, standard library."""
from collections import Counter
from itertools import combinations, permutations, product
from fractions import Fraction

def require(p):
    if not p:
        raise ArithmeticError("check failed")

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cross(a,b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))

def twice_section(vertices):
    """Clip a simplex of dimension two or three. Positions scaled by two."""
    keep={p for p,u in vertices if u>=1}
    for (a,s),(b,t) in combinations(vertices,2):
        if {s,t}=={0,2}:
            require(all((u+v)%2==0 for u,v in zip(a,b)))
            keep.add(tuple((u+v)//2 for u,v in zip(a,b)))
    return keep

def fan(poly):
    """Triangulate the clipped polygon, with zero, three or four vertices."""
    if len(poly)<3:
        return []
    p=list(sorted(poly))
    if len(p)==3:
        return [p]
    require(len(p)==4)
    a=p[0]
    for b,c,d in permutations(p[1:]):
        u,v,w=(sub(t,a) for t in (b,c,d))
        if dot(cross(u,v),cross(v,w))>0 and dot(cross(sub(a,b),sub(c,b)),cross(sub(c,d),sub(a,d)))>0:
            return [(a,b,c),(a,c,d)]
    raise ArithmeticError("invalid section")

def tetra(positions,values):
    """Clip a tetrahedron at height 1/2 and sum determinants, not slicing densities."""
    vert=list(zip([tuple(2*x for x in p) for p in positions],values))
    if max(values)<=1:
        return 0,0
    ref=next(p for p,u in vert if u==2)
    cap=twice_section(vert)-{p for p,u in vert if u==2}
    faces=fan(cap)
    per16=0
    for a,b,c in faces:
        g=cross(sub(b,a),sub(c,a))
        per16+=sum(max(abs(x),abs(y)) for x,y in combinations(g,2))
    for f in combinations(vert,3):
        faces.extend(fan(twice_section(f)))
    vol48=sum(abs(dot(sub(a,ref),cross(sub(b,ref),sub(c,ref)))) for a,b,c in faces)
    return Fraction(vol48,2),per16

T=[(0,0,0),(0,1,1),(1,0,1),(1,1,0)]
O=[tuple(s*int(j==i) for j in range(3)) for i in range(3) for s in [-1,1]]
def tables():
    for bits in product([0,2],repeat=4):
        k=sum(bits)//2
        require(tetra(T,bits)==([0,1,4,7,8][k],[0,3,8,3,0][k]))
    tested=0
    for bits in product([0,2],repeat=6):
        k=sum(bits)//2
        if not all((bits[i]+bits[i+1]<=2 if k<=3 else bits[i]+bits[i+1]>=2)
                   for i in [0,2,4]):
            continue
        centre=[0,0,1,1,1,2,2][k]
        pieces=[tetra([(0,0,0)]+[O[j] for j in f],[centre]+[bits[j] for j in f])
                for f in product([0,1],[2,3],[4,5])]
        require(tuple(map(sum,zip(*pieces)))==([0,2,10,16,22,30,32][k],[0,8,18,18,18,8,0][k]))
        tested+=1
    print("Matched the cell tables on 16 tetrahedral and",tested,"octahedral labelings.")

ROOTS={sub(x,y) for x in O for y in O if dot(x,y)==0}
def distance_key(x):
    return tuple(100*z-j for z,j in zip(x,(1,2,4)))

def flags_table():
    out=[]
    pairs=[(0,2),(0,4),(2,4),(0,3),(0,5),(2,5)]
    for mask in product([0,1],repeat=6):
        p,q,r,u,v,w=mask
        if not (r<=q<=p and u<=v<=q and w<=v and w<=r):
            continue
        edges=[x for bit,x in zip(mask,pairs) if bit]
        triangles=Counter(sum(set(e)<=set(f) for e in edges) for f in product([0,1],[2,3],[4,5]))
        vertices=Counter(sum(k in e for e in edges) for k in range(6))
        t=[triangles[i] for i in range(4)]
        o=[vertices[i] for i in range(5)]
        dv=dot(t,[1,3,3,1])+dot(o,[2,8,6,8,2])-48
        dp=dot(t,[3,5,-5,-3])+dot(o,[8,10,0,-10,-8])-16*(6-len(edges))
        require(dv==4*(1-r)-10*(1-v)-22*(1-p)-6*p*(1-q))
        require(dp==-24*(1-p))
        def digits(xs):
            return ''.join(map(str,xs))
        out.append((p+q+r,digits([u,v,w]),len(edges),digits(t),digits(o),dv,dp))
    require(len(out)==10)
    print("p q d triangles vertices dV dP")
    for row in sorted(out):
        print(*row)

def check_sets():
    """Grow a compressed family, recounting changed cells from the vertex labels."""
    cells=Counter()
    lattice=set()
    vol=per=edges=I=J=eta=0
    points=[x for x in product(range(-11,12),repeat=3) if sum(x)%2==0 and
            dot(distance_key(x),distance_key(x))<=1100**2]
    for x in sorted(points,key=lambda p:dot(distance_key(p),distance_key(p))):
        lattice.add(x)
        edges+=sum(sub(x,v) in lattice for v in ROOTS)
        for kind,keys,vs,ps in [
            (0,product([0,1],repeat=3),[0,1,4,7,8],[0,3,8,3,0]),
            (1,O,[0,2,10,16,22,30,32],[0,8,18,18,18,8,0])]:
            for v in keys:
                k=(kind,sub(x,v))
                m=cells[k]
                vol+=vs[m+1]-vs[m]
                per+=ps[m+1]-ps[m]
                cells[k]+=1
        a,b,c=sorted(map(abs,distance_key(x)),reverse=True)
        I+=b+c<100
        J+=a-c<100
        eta+=a+b>100 and a+c<100
        require(vol==48*len(lattice)+4*I-10*J-22-6*eta)
        require(per==16*(6*len(lattice)-edges)-24)
    print("Checked both identities on",len(lattice),"successive compressed sets.")

def examples():
    for t in range(1,8):
        A={x for x in product(range(-2*t,2*t+1),repeat=3)
           if (sum(x)+t)%2==0 and sum(map(abs,x))<=3*t}
        n=len(A)
        d=6*n-sum(sub(x,v) in A for x in A for v in ROOTS)//2
        require(n==16*t**3+15*t**2+6*t+1)
        require(d==48*t**2+30*t+6)
        require((d+1)**3<432*n**2)
        print("t",t,"sites",n,"edges",6*n-d,"deficit",d)

if __name__=="__main__":
    tables()
    flags_table()
    check_sets()
    examples()

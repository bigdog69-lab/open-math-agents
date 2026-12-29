"""An independent whole-cell area, volume and ball test, using integers.

Use one representative of each reflected family of faces of the cell
at the origin. The orientation convention is outward from this cell.
"""
from math import isqrt
from fractions import Fraction
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions.")

data=json.loads(Path("surface.json").read_text(encoding="ascii"))
Q,m,n=data["unit"],data["m"],data["n"]
assert all(type(t) is int and t>1 for t in (Q,m,n))
assert Q%2==0 and len(data["xy"])==n+1
mesh=[]
for row in data["xy"]:
    assert len(row)==m+1
    arc=[]
    for j,(x,y) in enumerate(row):
        assert type(x) is type(y) is int and 0<=x<=y<=Q//2
        z,remain=divmod(j*y,m)
        assert not remain and y>0 and (x==0)==(not mesh)
        if mesh:
            assert mesh[-1][j][1]<y
        arc.append((x,y,z))
    mesh.append(arc)
assert all(x==y==Q//2 for x,y,z in mesh[-1])


def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]


def sub(a,b):
    return (a[0]-b[0],a[1]-b[1],a[2]-b[2])


def clear_edge(a,b):
    r=sub(b,a)
    s=-dot(a,r)
    t=dot(r,r)
    assert 2*dot(a,a)>=Q**2
    if 0<s<t:
        assert (2*dot(a,a)-Q**2)*t>=2*s*s


def clear_triangle(a,b,c,u,v,cross2,flux):
    if 2*flux**2>=Q**2*cross2:
        return
    # Test the three edges. Exclude an interior stationary point for
    # squared distance when the plane cuts the open inscribed sphere.
    clear_edge(a,b)
    clear_edge(b,c)
    clear_edge(c,a)
    au,av=-dot(a,u),-dot(a,v)
    s=au*dot(v,v)-av*dot(u,v)
    t=av*dot(u,u)-au*dot(u,v)
    assert s<=0 or t<=0 or s+t>=cross2


six_volume=area_lo=triangles=0
scale=10**14
def face(a,b,c,mult,kind):
    global six_volume,area_lo,triangles
    u,v=sub(b,a),sub(c,a)
    normal=tuple(u[j]*v[k]-v[j]*u[k] for j,k in ((1,2),(2,0),(0,1)))
    if kind=="wall":
        assert normal[0]==0 and normal[1]==normal[2]>0
    else:
        assert normal[0]>0
    norm2=dot(normal,normal)
    flux=dot(normal,a)
    clear_triangle(a,b,c,u,v,norm2,flux)
    six_volume+=mult*flux
    # Physical area of a triangle is |cross|/Q^2 after scaling by sqrt(2).
    area_lo+=mult*isqrt(norm2*scale**2)
    triangles+=mult


def along_x(p):
    x,y,z=p
    return (Q-x,y,z)


def along_y(p):
    x,y,z=p
    return (x,Q-y,z)


for j in range(m):
    face((Q,0,0),along_x(mesh[0][j]),along_x(mesh[0][j+1]),16,"cap")
for i in range(n):
    row,nextrow=mesh[i],mesh[i+1]
    for j in range(m):
        for a,b,c in ((row[j],nextrow[j],row[j+1]),
                      (nextrow[j+1],row[j+1],nextrow[j])):
            face(along_x(a),along_x(b),along_x(c),16,"x")
            face(along_y(a),along_y(c),along_y(b),16,"y")
    x,t,_=row[m]
    y,s,_=nextrow[m]
    a,b=(-x,Q-t,t),(x,Q-t,t)
    c,d=(y,Q-s,s),(-y,Q-s,s)
    if a!=b:
        face(a,c,b,8,"wall")
    face(a,d,c,8,"wall")
assert six_volume==12*Q**3
lower=Fraction(area_lo,scale*Q**2)
upper=Fraction(area_lo+triangles,scale*Q**2)
assert Fraction("16.95835")<lower<upper<Fraction("16.95835647")
print("PASS  whole cell,",triangles,"triangles with multiplicities")
print("PASS  signed volume 2 before scaling, 4 sqrt(2) after scaling")
print("PASS  all triangles outside the open ball")
print("PASS  area between 16.95835 and 16.95835647")

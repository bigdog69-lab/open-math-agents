"""Optional reconstruction of the candidate polygons. Requires NumPy and SciPy.

The search uses floating point arithmetic. The certificate is verified separately
by exact arithmetic. The default run never overwrites a certificate.
"""
from math import log, pi, sqrt
from pathlib import Path
import json
import sys
import numpy as np
from scipy.integrate import solve_bvp

from verify import field, add, sub, det, verify

scale = 10**7
D = scale**2
arrows = [((0,0),(1,0),38), ((1,0),(0,0),67),
          ((2,0),(3,0),225), ((0,2),(1,2),124),
          ((2,0),(2,1),192), ((0,2),(0,3),128), ((1,1),(0,0),320)]


def sample(c, radii, n=12288):
    """Solve for a constant drift added to d(log r)/d theta on one turn."""
    x,y = c
    # Time rescaling by a factor of four leaves the graphs unchanged.
    w,a,b,g,d,e,m = np.array([k for _,_,k in arrows])/4
    j = np.array([[-a+2*b*x-m*y, -m*x+2*g*y], [2*d*x-m*y, -m*x+2*e*y]])
    mu = j.trace()/2
    h = j-mu*np.eye(2)
    om = sqrt(np.linalg.det(h))
    change = np.array([[1,0],[-h[0,0]/om,-h[0,1]/om]])
    back = np.linalg.inv(change)

    def rhs(t, l, drift):
        u,v = np.cos(t), np.sin(t)
        z = back[1,0]*u+back[1,1]*v
        P = b*u*u-m*u*z+g*z*z
        Q = d*u*u-m*u*z+e*z*z
        a1,a2 = P/om, (change[1,0]*P+change[1,1]*Q)/om
        f,g1 = u*a1+v*a2, u*a2-v*a1
        return (mu/om+np.exp(l)*f)/(1+np.exp(l)*g1)+drift[0]

    t = np.arange(n)*(2*pi/n)
    if np.linalg.det(back)<0:
        t=t[::-1]
    rays = np.rint((back@np.array([np.cos(t),np.sin(t)])).T*scale).astype(int)
    lengths = []
    for radius in radii:
        def boundary(left, right, drift):
            return [left[0]-log(radius), right[0]-log(radius)]
        nodes = np.linspace(0., 2*pi, 121)
        init = np.full((1,len(nodes)), log(radius))
        result = solve_bvp(rhs, boundary, nodes, init, p=[0.], tol=2.e-8, max_nodes=4000)
        if not result.success:
            raise RuntimeError(result.message)
        print(c, 'starting radius', radius, 'drift', result.p[0])
        lengths.append(np.rint(scale*np.exp(result.sol(t)[0])).astype(int))
    return np.column_stack((rays,*lengths)).tolist()


def edge(p,q,h):
    E = sub(q,p)
    a,z = field(p,D),field(q,D)
    b = sub(add(a,z),field(E,0))
    return all(h*det(E,t)>0 for t in (a,b,z))


def thin(rows,c,sign):
    """Greedily merge adjacent sectors while both chords pass the edge tests."""
    pairs = [[(c[0]*D+u*r,c[1]*D+v*r) for r in (a,b)] for u,v,a,b in rows]
    pairs.append(pairs[0])

    def good(i,j):
        a,b = pairs[i]
        r,t = pairs[j]
        return edge(a,r,-sign) and edge(b,t,sign)

    keep = []
    i = 0
    while i<len(rows):
        keep.append(pairs[i])
        j = i+1
        while j<=len(rows) and good(i,j):
            j += 1
        if j == i+1:
            raise ValueError('Refine the angular grid.')
        i = j-1
    return zip(*keep)


def generate():
    bands = []
    for c, r, R, s in [((1,1),.04,.21,-1),((2,3),.06,.41,1)]:
        inner,outer = thin(sample(c,(r,R)),c,s)
        bands.append(dict(center=c,time_direction=s,inner=inner,outer=outer))
    reactions = [dict(source=a,target=b,rate=k) for a,b,k in arrows]
    ans = dict(species=['X','Y'],reactions=reactions,denominator=D,annuli=bands)
    return json.dumps(ans,separators=(',',':')).replace('],[','],\n[')+'\n'


if __name__ == '__main__':
    raw = generate()
    print('Identical to supplied certificate', raw==Path(__file__).with_name('answer.json').read_text())
    if len(sys.argv)==2:
        out = Path(sys.argv[1])
        with out.open('x') as f:
            f.write(raw)
        verify(out)

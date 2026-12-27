"""Independent exact tests of the geometry and certificate checker."""
from fractions import Fraction as Q
from itertools import product
import unittest

from six_geometry import Incidence, setup
from check_six import verify


def orient(a,b,c):
    x,y = a
    u,v = b
    w,z = c
    return (u-x)*(z-y)-(v-y)*(w-x)


def meet(a,b,c,d):
    for j in (0,1):
        if max(a[j],b[j]) < min(c[j],d[j]) or max(c[j],d[j]) < min(a[j],b[j]):
            return False
    return (orient(a,b,c)*orient(a,b,d) <= 0 and
            orient(c,d,a)*orient(c,d,b) <= 0)


def reflect(x,u,v):
    n = [j-i for i,j in zip(u,v)]
    t = Q(2*sum((i-j)*k for i,j,k in zip(x,u,n)),sum(k*k for k in n))
    return tuple(2*j-i+t*k for i,j,k in zip(x,u,n))


def contacts(p):
    return {(i,j) for i in range(4) for j in range(i+2,6)
            if meet(p[i],p[i+1],p[j],p[j+1])}


def yz(p,i,j):
    a,b,c,d = (p[k] for k in (i,i+1,j,j+1))
    s,t = orient(c,d,a), orient(c,d,b)
    return Q(s*b[1]-t*a[1],s-t)


class Geometry(unittest.TestCase):
    def test_closed_segments(self):
        f = Incidence("OTUabcd")
        names = {v:k for k,v in f.vars.items()}
        tests = [[names[x] for x in clause] for clause in f.separators("ab","cd")]
        p = dict(O=(0,0),T=(1,0),U=(0,1))
        points = list(product((-1,0,1),repeat=2))
        n = 0
        for a,b,c,d in product(points,repeat=4):
            if a==b or c==d:
                continue
            p.update(a=a,b=b,c=c,d=d)
            separated = any(all(orient(p[i],p[j],p[k])>0 for i,j,k in group)
                            for group in tests)
            self.assertEqual(not separated,meet(a,b,c,d))
            n += 1
        self.assertEqual(n,5184)

    def test_sign_rule(self):
        f = Incidence("zabcd")
        f.grassmann()
        # Signs of the six factors, unconstrained except by the three-term rule.
        words = ("zab","zcd","zac","zdb","zad","zbc")
        seen = 0
        for s in product((-1,0,1),repeat=6):
            value = {}
            for w,k in zip(words,s):
                value[f.area(w)] = k>0
                value[f.area(w[::-1])] = k<0
            vals = {a*b for a,b in zip(s[::2],s[1::2])}
            mixed = vals=={0} or {-1,1} <= vals
            sat = all(any(value[abs(v)] == (v>0) for v in c)
                      for c in f.clauses if all(abs(v) in value for v in c))
            self.assertEqual(sat,mixed)
            seen += 1
        self.assertEqual(seen,729)

    def test_coordinates(self):
        # This tests cyclic normalization, affine signs and products on
        # coincident, collinear, generic and centrally symmetric points.
        f = Incidence("abcdz")
        f.affine()
        f.grassmann()
        points = [(0,0),(1,0),(0,1),(2,0),(-1,0),(0,-1)]
        for v in product(points,repeat=3):
            p = dict(zip(f.names,[(0,0),(1,0),*v]))
            truth = {b:orient(p[i],p[j],p[k])>0 for (i,j,k),b in f.vars.items()}
            for c in f.clauses:
                self.assertTrue(any(truth[abs(k)] == (k>0) for k in c))

    def test_certificate_rejects(self):
        f = setup("far")
        for invalid in [([0],[]), ([1],[]), ([1], [([],[])]),
                        ([1],[([], [0])]), ([1],[([],[-1])]), ([1],[([], [1])])]:
            with self.assertRaises(ValueError):
                verify(f,invalid)

    def test_two_axes_matter(self):
        # Simple pair, but on the first axis alone both reflected diagrams
        # have contacts on both sides. Coordinates from the text, scaled by 100.
        p = [(10,-160),(-94,100),(0,0),(100,0),(169,25),(35,-81),(-59,25)]
        r = list(p)
        r[0] = reflect(p[0],p[1],p[2])
        r[6] = reflect(p[6],p[4],p[5])
        def spin(a):
            return a[:4]+[(x,-y) for x,y in a[4:]]
        self.assertEqual(contacts(p),set())
        self.assertEqual(contacts(spin(r)),set())
        for a,pairs in [(spin(p),{(0,5),(1,5)}),(r,{(0,3),(0,4)})]:
            self.assertEqual(contacts(a),pairs)
            heights = [yz(a,i,j) for i,j in pairs]
            self.assertLess(min(heights),0)
            self.assertGreater(max(heights),0)


if __name__ == "__main__":
    unittest.main()


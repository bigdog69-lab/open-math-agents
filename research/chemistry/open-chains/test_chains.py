"""Run with python3 -B test_chains.py in this directory."""
import unittest
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from spins import box, sine, cosine, PI, S, planar, simple, double, single
from six_edges import classify, contact_sign, impossible, overlap, certify_arm, N, one_class, lifted_finish


class Tests(unittest.TestCase):
    def test_pi(self):
        lower = Q(3141592653589793238462643383279, 10**30)
        self.assertLess(Q(PI.lo,S), lower)
        self.assertGreater(Q(PI.hi,S), lower + Q(1,10**30))

    def test_special_values(self):
        for a, x in ((0,0), (30,Q(1,2)), (90,1), (150,Q(1,2)), (-90,-1), (180,0)):
            self.assertLessEqual(sine(a).lo, x*S)
            self.assertGreaterEqual(sine(a).hi, x*S)

    def test_circle(self):
        for a in range(-360,361):
            s, c = sine(a), cosine(a)
            b = s*s+c*c
            self.assertLessEqual(b.lo,S)
            self.assertGreaterEqual(b.hi,S)
            self.assertLess(b.hi-b.lo, 10000)

    def test_division(self):
        for n,t in product(range(-40,40),range(1,9)):
            r = box(n)/t
            self.assertLessEqual(r.lo*t,n*S)
            self.assertGreaterEqual(r.hi*t,n*S)

    def test_intersection(self):
        a,b,c,d = [(box(x),box(y)) for x,y in ((-1,-3),(1,5),(-1,4),(1,-2))]
        self.assertTrue(contact_sign(a,b,c,d,1))
        self.assertFalse(contact_sign(a,b,c,d,-1))

    def test_ambiguous(self):
        a,b,c,d = [(box(x),box(y)) for x,y in ((-2,-3),(2,3),(-4,-6),(4,6))]
        for sign in (1,-1):
            self.assertFalse(contact_sign(a,b,c,d,sign))

    def test_invalid(self):
        for a in ([1]*10,[181]+[1]*10,[1]*10+[0],[1]*10+[0.5]):
            with self.assertRaises(ValueError):
                classify(a)

    def test_bad_arm(self):
        self.assertFalse(certify_arm([20],[1,5],(N,0,'+')))
        self.assertFalse(certify_arm([20],[1,5],(N-1,0,'+')))
        self.assertTrue(certify_arm([20],[1,5],(1,10,'+')))

    def test_one_arm(self):
        self.assertEqual(classify([7,65,7,40,9,38,13,12,3,10,52])[0], 'one arm')

    def test_two_arms(self):
        self.assertEqual(classify([9,33,14,67,6,49,11,1,3,1,27])[0], 'two arms')

    def test_single(self):
        self.assertTrue(single([19,90,11,47,2], [10,1,18,15,3,40], '+-++-', 2))

    def test_double(self):
        a,L = [9,33,14,67,6],[49,11,1,3,1,27]
        self.assertTrue(double(a,L,'++-+-',3,3,25,1))
        self.assertIsNone(double(a,L,'++-+-',3,3,25,-1))
        self.assertFalse(single(a,L,'++-+-',3))

    def test_overlapping(self):
        a,L = [26,136,15,118,31],[692,224,1,10,62,186]
        self.assertTrue(overlap(a,L,'++--+',3,True,True,-1))
        self.assertFalse(overlap(a,L,'++--+',3,True,True,1))
        self.assertEqual(classify(a+L)[0], 'lifted turn')

    def test_exact_contact(self):
        a,L = [4,26,12,124,28],[81,3,11,30,30,155]
        self.assertTrue(impossible(a,L,'-++--'))
        self.assertTrue(simple(planar(a,L,'-+++-',2)[0]))
        self.assertTrue(one_class(a,L))
        self.assertTrue(lifted_finish(a,L))

    def test_distinct(self):
        all_rows = set()
        for file, n in (('sample.csv',20995), ('stress.csv',811)):
            rows = Path(file).read_text().splitlines()
            self.assertEqual(len(rows), n)
            all_rows.update(tuple(map(int,row.split(','))) for row in rows)
        self.assertEqual(len(all_rows),21806)


if __name__ == '__main__':
    unittest.main()


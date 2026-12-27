"""Sufficient tests for connectivity of all flat drawings of six specified edges.

Usage: python3 six_edges.py sample.csv
       python3 six_edges.py 9 33 14 67 6 49 11 1 3 1 27

Angles in integer degrees then integer lengths. Rescale rational lengths uniformly.
The proof of the criterion is in paper.pdf. No external packages are needed.
"""
import csv
import hashlib
import itertools
from collections import Counter
from functools import lru_cache
from math import isqrt
from pathlib import Path
import sys

from spins import S, Q, box, check_input, cosine, double, flip, planar, simple, sine

N = 10**15
SAMPLE = "4062f3ff900822c4e9fe34eb4f0a68145986b4f5d015b9b2003cc110bccad70c"


def endpoints(angles, lengths, signs):
    """Points of one arm, measured from the joint with its first vector east."""
    x = y = box(0)
    d = 0
    for j, length in enumerate(lengths):
        if j:
            d += (1 if signs[j-1] == '+' else -1)*(180-angles[j-1])
        x = x + length*cosine(d)
        y = y + length*sine(d)
        yield x, y


def support(points):
    """Search for (p,q)/N in the open unit disk, positive on every point.

    For q with sign e, the lower bound on x + (q/p)y is increasing in
    |q/p| if the lower bound of e*y is positive. Use these inequalities
    for search and then verify all dot products directly.
    """
    best = (0, 0)
    if all(x.lo > 0 for x, y in points):
        return N-1, 0
    for e in (1, -1):
        a, b = 0, 1
        for x, y in points:
            if x.lo > 0:
                continue
            c = y.lo if e > 0 else -y.hi
            if c <= 0:
                break
            if (-x.lo)*b > a*c:
                a, b = -x.lo, c
        else:
            # Approximate the optimum from strictly inside the unit disk.
            p = isqrt((N-4)**2 * b*b // (a*a+b*b))
            q = e*(a*p//b + 1)
            if p > best[0] and p*p+q*q < N*N and all((p*x + q*y).lo > 0 for x,y in points):
                best = p, q
    return best


@lru_cache(maxsize=2048)
def best_arm(angles, lengths):
    """Both signs for the first turn give the same bound by reflection."""
    best = (0, 0, '+'*len(angles))
    for tail in itertools.product('+-', repeat=len(angles)-1):
        signs = '+' + ''.join(tail)
        p, q = support(list(endpoints(angles, lengths, signs)))
        if p > best[0]:
            best = p, q, signs
    return best


def certify_arm(angles, lengths, witness):
    p, q, signs = witness
    check_input(angles, lengths, signs)
    if type(p) is not int or type(q) is not int or p < 0 or p*p + q*q >= N*N:
        return False
    if (p, q) == (0, 0):
        return True
    return all((p*x + q*y).lo > 0 for x,y in endpoints(angles, lengths, signs))


def arms(angles, lengths, i):
    # Reverse the prefix edge order, keeping the original vector orientations.
    return ((angles[:i][::-1], lengths[:i+1][::-1]), (angles[i+1:], lengths[i+1:]))


def negative(angle, p, q):
    """Upper enclosure of the disk at the prescribed two vertical components."""
    a, b, c = box(p)/N, box(q)/N, cosine(angle)
    return (1-c*c-a*a-b*b-2*c*a*b).hi < 0


def tilt(angles, lengths, one_arm_only):
    for i in (1, 3):
        left, right = arms(angles, lengths, i)
        L, R = best_arm(*left), best_arm(*right)
        for A, B in (((L, (0,0,R[2])), ((0,0,L[2]), R)) if one_arm_only else ((L,R),)):
            if negative(angles[i], A[0], B[0]):
                if not (certify_arm(*left, A) and certify_arm(*right, B)):
                    raise ArithmeticError("inconsistent support witness")
                return i, A, B
    return None



def contact_sign(a, b, c, d, sense):
    """Prove a separating line or that every contact has sense*y > 0."""
    from spins import separated, side
    if separated(a, b, c, d):
        return True
    if any(min((sense*x[1]).lo, (sense*y[1]).lo) > 0 for x, y in ((a,b),(c,d))):
        return True
    # A nonparallel intersection has y = (u*b_y - v*a_y)/(u-v).
    u, v = side(c,d,a), side(c,d,b)
    return (sense*(u*b[1]-v*a[1])*(u-v)).lo > 0


def overlap(angles, lengths, start, axis, left, right, sense):
    """Criterion also works on longer chains. Only the two end edges may
    be moved in addition to an interior pivot."""
    check_input(angles, lengths, start)
    if (not 2 <= axis < len(lengths)-2 or not (left or right)
            or sense not in (1,-1)):
        return False
    mid = flip(start, axis)
    end = list(mid)
    if left:
        end[0] = '-' if mid[0] == '+' else '+'
    if right:
        end[-1] = '-' if mid[-1] == '+' else '+'
    if not all(simple(planar(angles,lengths,s,axis)[0]) for s in (start, ''.join(end))):
        return False
    p, _ = planar(angles, lengths, mid, axis)
    return all(contact_sign(p[i],p[i+1],p[j],p[j+1],sense)
               for i in range(axis) for j in range(axis+1, len(lengths)))


def find_overlap(angles, lengths, codes):
    for s in sorted(codes):
        for i in (2,3):
            mid = flip(s, i)
            for left, right in ((True,False),(False,True),(True,True)):
                end = list(mid)
                for k, apply in ((0,left),(-1,right)):
                    if apply:
                        end[k] = '-' if mid[k] == '+' else '+'
                r = ''.join(end)
                if (flip(r,0) if r[0]=='-' else r) not in codes:
                    continue
                for sense in (1,-1):
                    if overlap(angles, lengths, s, i, left, right, sense):
                        return 'overlap', (s, i, left, right, sense)
    return None



def impossible(angles, lengths, code):
    """Exclude only proven self-intersections, including some exact contacts."""
    from spins import side
    p, dirs = planar(angles, lengths, code, 2)
    for i in range(4):
        for j in range(i+2,6):
            a,b,c,d = p[i],p[i+1],p[j],p[j+1]
            if ((side(a,b,c)*side(a,b,d)).hi < 0 and
                    (side(c,d,a)*side(c,d,b)).hi < 0):
                return True
        # Two equally long edges sum along their bisector. A sufficiently
        # long next edge exactly opposite that bisector hits their start.
        if (lengths[i] == lengths[i+1] and lengths[i+2] >= 2*lengths[i]
                and (2*dirs[i+2]-dirs[i]-dirs[i+1]) % 720 == 360):
            return True
    return False


def one_class(angles, lengths):
    # Fix the first sign by mirror symmetry. Retain all ambiguous codes.
    possible = {t[0] == t[2] for t in itertools.product('+-', repeat=4)
                if not impossible(angles,lengths,'+'+''.join(t))}
    return len(possible) <= 1



def lifted_finish(angles, lengths):
    """Theorem F. Search from any certified simple flat start.

    Check every possible contact between the stationary edges and the moving
    tail of the flat turn. Its signed y must be positive on the chosen side.
    The actual motion finishes in a raised state, so no flat target is needed.
    """
    for rest in itertools.product('+-',repeat=4):
        start = '+' + ''.join(rest)
        if not simple(planar(angles,lengths,start,2)[0]):
            continue
        for axis in (2,3):
            target = flip(start,axis)
            p, _ = planar(angles,lengths,target,axis)
            for sense in (1,-1):
                if all(contact_sign(p[i],p[i+1],p[j],p[j+1],sense)
                       for i in range(axis+1) for j in range(axis+1,6)
                       if i+1 < j):
                    return start, axis, sense
    return None


def rotations(angles, lengths):
    """Return either a certified single or double move changing relative sign."""
    codes = {'+'+''.join(w) for w in itertools.product('+-', repeat=4)
             if simple(planar(angles, lengths, '+'+''.join(w), 3)[0])}
    if len({s[1] == s[3] for s in codes}) < 2:
        if one_class(angles, lengths):
            return 'at most one class', ()
        return 'unresolved', ()
    for s in sorted(codes):
        for i in (2,3):
            if flip(s, i) in codes:
                return 'single', (s, i)
    mixed = find_overlap(angles, lengths, codes)
    if mixed:
        return mixed
    for s in sorted(codes):
        for i in (2,3):
            # Reversing all signs gives a congruent flat state.
            if flip('-' + flip(s, i)[1:], 0) not in codes:
                continue
            for e in (1,-1):
                for k in range(0, 401):
                    for j in ((k,-k) if k else (0,)):
                        out = double(angles, lengths, s, i, j, 100, e)
                        if out is not None:
                            return 'double', (s, i, j, 100, e)
    return 'unresolved', ()


def classify(row):
    z, L = tuple(row[:5]), tuple(row[5:])
    check_input(z, L, '+++++')
    for one in (True, False):
        witness = tilt(z, L, one)
        if witness:
            return ('one arm' if one else 'two arms'), witness
    lifted = lifted_finish(z, L)
    if lifted:
        return 'lifted turn', lifted
    mode, cert = rotations(z, L)
    if mode == 'unresolved':
        mode, cert = rotations(z[::-1], L[::-1])
        if cert:
            return mode, ('from other end',) + cert
    return mode, cert


def main(args):
    if len(args) == 11:
        print(classify([int(i) for i in args]))
        return
    if len(args) != 1:
        raise SystemExit(__doc__)
    path = Path(args[0])
    with path.open(newline='', encoding='ascii') as f:
        rows = [tuple(map(int, r)) for r in csv.reader(f)]
    if path.name == 'sample.csv':
        if (len(set(rows)) != 20995 or len(rows) != 20995 or
                hashlib.sha256(bytes(v for r in rows for v in r)).hexdigest() != SAMPLE):
            raise ArithmeticError("unexpected sample")
    counts = Counter()
    for i, row in enumerate(rows, 1):
        mode, witness = classify(row)
        if mode in ('unresolved', 'double'):
            print(i, row, mode, witness, flush=True)
        counts[mode] += 1
    for name in ('one arm','two arms','lifted turn','single','overlap','double','at most one class','unresolved'):
        print(name, counts[name])
    if counts['unresolved']:
        raise SystemExit(1)


if __name__ == '__main__':
    main(sys.argv[1:])


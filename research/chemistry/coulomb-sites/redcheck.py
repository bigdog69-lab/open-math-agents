"""Check the second case of the six-site calculation. Python 3.10+ with optional python-flint.

The gzip stream contains one line per instruction, traversed depth first.
Only successful completion and exact consumption count as verification.
"""
import gzip, json, sys, math
from fractions import Fraction
from pathlib import Path
from itertools import combinations
from collections import Counter
from vaccheck import initial, leaf, diff, add, pair_vector, negate, geometric

if not __debug__:
    raise SystemExit('Enable assertions.')
edges = list(combinations(range(6), 2))
unit = [pair_vector(i,j,edges) for i,j in edges]
S = 64
z = unit[0]

def scaled(v,c):
    return tuple(c*t for t in v)

def first_rows():
    # The four blue sites are sorted in advance at the distinguished red site.
    # The pair (0,1) minimizes costs among pairs containing 0, so w05 >= w01.
    rows = initial(0,edges)
    J = [2,3,4,5]
    J.append(1)
    assert (diff(unit[4],unit[0]),0) in rows
    for a,b in zip(J,J[1:]):
        rows.append((diff(unit[a-1],unit[b-1]),0))
    for count in range(2,6):
        npair = math.comb(count,2)
        # Cauchy and negative type give (sum w_ij)^2 >=
        # npair^3 * (min w_0i)^2 / count^2 on this subset of neighbors.
        floor = math.isqrt(npair**3 * 10000**2 // count**2)
        assert floor**2 * count**2 <= npair**3 * 10000**2
        for sites in combinations(J,count):
            last = sites[-1]
            row = scaled(unit[last-1],-floor)
            for i,j in combinations(sites,2):
                row = add(row, pair_vector(i,j,edges,10000))
            rows.append((row,0))
    # d(1,i) <= d(1,0) + d(0,i) <= 2 d(1,0).
    for i in range(2,6):
        rows.append((diff(pair_vector(1,i,edges,2),z),0))
    return rows

def consequences(v,p,lo,hi):
    assert len(v)==6 and sum(v)==0 and len(p)==len(edges)
    assert all(type(i) is int for i in v+p)
    out = [Fraction(0)] * len(edges)
    # For r=w_ij/w_01, bound the sum of -v_i v_j/r^2 from above.
    for k,(i,j) in enumerate(edges):
        coef = -v[i]*v[j]
        if coef<0:
            a = Fraction(p[k],S)
            assert a>=0
            if a==0:
                # Omit this negative term using the exact bound -1/r^2 <= 0.
                continue
            # Tangent to r^(-2) at a, a global lower bound.
            out[0] += coef*3/a**2
            out[k] -= coef*2/a**3
        elif coef>0:
            assert 1<=k<=8 and lo[k]>0
            a = Fraction(lo[k],S)
            if hi[k]==0:
                out[0] += coef/a**2
            else:
                b = Fraction(hi[k],S)
                assert b>=a
                # The chord through (a,1/a^2),(b,1/b^2).
                slope = -(a+b)/(a*b)**2
                out[0] += coef*(1/a**2-a*slope)
                out[k] += coef*slope
    factor = math.lcm(*(t.denominator for t in out))
    return tuple(int(factor*t) for t in out)

def verify(path):
    counts = Counter()
    with gzip.open(path,'rt',encoding='ascii') as f:
        def take():
            item = json.loads(next(f))
            assert type(item) is list and type(item[0]) is int
            counts[item[0]]+=1
            return item
        assert json.loads(next(f))==[0,6,S,"strict"]
        rows = first_rows()
        def visit(lo,hi):
            kind,*rest = take()
            if kind==0:
                assert len(rest)==1
                leaf(rows,rest[0])
                return
            if kind==5:
                v,p=rest
                rows.append((consequences(v,p,lo,hi),0))
                visit(lo,hi)
                rows.pop()
                return
            if kind==6:
                i,k=rest
                assert type(i) is int and type(k) is int and 1<=i<=8
                assert lo[i]<k and (hi[i]==0 or k<hi[i])
                a = diff(scaled(z,k),scaled(unit[i],S))
                # First four positions form a decreasing list. A lower bound
                # transfers to the left and an upper bound to the right.
                upper=hi[:]
                for j in (range(i,5) if i<=4 else [i]):
                    upper[j]=min(k,upper[j]) if upper[j] else k
                rows.append((a,0))
                visit(lo,upper)
                rows.pop()
                lower=lo[:]
                for j in (range(1,i+1) if i<=4 else [i]):
                    lower[j]=max(k,lower[j])
                rows.append((negate(a),0))
                visit(lower,hi)
                rows.pop()
                return
            assert kind in (1,2)
            rule = [kind]+rest
            choices=list(geometric(rule,edges))
            assert choices
            for j,a in enumerate(choices):
                pos=len(rows)
                rows.append((a,0))
                if kind==2:
                    _,v,r,order=rule
                    k=order[j]
                    for i in order:
                        if i!=k:
                            rows.append((diff(scaled(unit[i],r[i]),scaled(unit[k],r[k])),0))
                visit(lo,hi)
                del rows[pos:]
        visit([0]+[S]*4+[S//2]*4+[0]*6,[0]*15)
        assert next(f,None) is None
    print("PASS red site",sum(counts.values()),"instructions",dict(sorted(counts.items())))

if __name__=='__main__':
    import vaccheck
    print('Kernel via', 'pure Python' if vaccheck.fmpz_mat is None else 'python-flint')
    verify(Path(sys.argv[1]))

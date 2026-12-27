"""Finite part of the dimension proof. Read PROOFS.md for the geometry.
Run with Python 3.10+. No packages or network access are required.
"""
import csv
import json
import math
from pathlib import Path
from collections import Counter
from itertools import combinations
from fractions import Fraction
from verify import audit, need, word

ROOT = Path(__file__).resolve().parent

def read(name):
    return json.loads((ROOT/name).read_text(encoding='utf-8'))

def table(name):
    with (ROOT/name).open(encoding='utf-8', newline='') as f:
        return list(csv.DictReader(f))

def chars(s):
    need(s and all(x in '123456' for x in s) and s==''.join(sorted(set(s))),
         'invalid neuron list')
    return frozenset(s)

def source_code(q):
    words = [chars(x) if x!='∅' else frozenset() for x in q['words']]
    need(len(words)==len(set(words)) and frozenset() in words,'invalid code')
    need(set().union(*words)==set('123456'),'wrong labels')
    return frozenset(words)

def check_lower(q):
    W = source_code(q)
    cert = list(map(chars,q['certificate']))
    d,rule = q['odim'],q['rule']
    def trunk(label):
        return frozenset(w for w in W if label<=w)
    def sunflower(a,b,c):
        core = a & b
        need(core and a & c == core and b & c == core,'not a sunflower')
        return core
    if rule=='helly':
        need(d in (2,3) and len(cert)==d+1,'wrong Helly order')
        u = frozenset().union(*cert)
        need(all(len(c)==1 for c in cert) and len(u)==d+1,'duplicate neuron')
        need(not trunk(u) and all(trunk(u-x) for x in cert),'invalid minimal nonface')
    elif rule=='cycle':
        a,b,c,e = map(trunk,cert)
        need(d==2 and a&b and b&c and c&e and e&a,'missing edge')
        need(not (a&c or b&e),'missing nonedge')
    elif rule=='sunflower':
        y,a,b,c = map(trunk,cert)
        core = sunflower(a,b,c)
        need(d==3 and y&a and y&b and y&c and not y&core,'invalid transversal')
    elif rule=='hull':
        y,z,b,a,c = map(trunk,cert)
        core = sunflower(a,b,c)
        need(d==3 and y&b and y&b==z&b and not y&core,'invalid hull trace')
        need((y|z)&a and (y|z)&c,'hull misses petal')
    elif rule=='rim':
        need(d is None and q['rim_id'] in q['source_ids'],'wrong rim reference')
        i,j,k,l,m,p = cert
        need(i and all(k<=w for w in W if i|m<=w and not j<=w),'H1m')
        need(all(l<=w for w in W if j|m<=w and not i<=w),'H2m')
        need(trunk(k|l) and not trunk(k|l|m),'H3 or H4')
        need(any(not j<=w for w in trunk(i|m|p)),'H5 prime')
        need(trunk(j|m|p) and trunk(i|j|m),'H6 or H7')
        need(not trunk(i|j|k|m|p),'FA')
    else:
        raise ValueError('unknown lower-bound method')

def check_map(q,source):
    """Substitute the recorded rational affine map into each original row."""
    transform = q['map']
    d = q['dimension']
    need(source['file']==q['parent_file'] and source['sha256']==q['parent_sha256'],
         'parent reference changed')
    need(source['dimension']==len(transform)>d,'wrong dimension for slice')
    need(all(len(r)==d+2 and all(type(k) is int for k in r) and r[-1]>0
             for r in transform),'bad map')
    mat = [[Fraction(z,r[-1]) for z in r[:-1]] for r in transform]
    # Independent Gaussian elimination on the linear part.
    v = [r[:-1] for r in mat]
    for j in range(d):
        piv = next((row for row in v if row[j]),None)
        need(piv is not None,'slice loses rank')
        v = [[x-u[j]*y/piv[j] for x,y in zip(u,piv)] for u in v]
    for old,new in zip(source['regions'],q['regions'],strict=True):
        expected = set()
        for row in old:
            t = [sum(a*x[j] for a,x in zip(row[:-1],mat,strict=True))
                 for j in range(d+1)]
            t[-1] = row[-1]-t[-1]
            M = math.lcm(*(x.denominator for x in t))
            vec = [int(x*M) for x in t]
            need(any(vec[:-1]),'constant pullback')
            G = math.gcd(*vec)
            expected.add(tuple(i//G for i in vec))
        need(expected==set(map(tuple,new)),'affine substitution mismatch')

def verify():
    bounds = read('bounds.json')
    inputs = read('inputs.json')
    audit(inputs,read('exclusions.json'),table('witnesses.csv'))
    cases = {z['case']:z for z in bounds}
    need(len(cases)==len(bounds)==len(set(z['problem'] for z in bounds))==50,
         'expected 50 distinct questions')
    need(set(cases)=={f'{s} ({n})' for s in ('A.1','A.2','A.3','B.1','B.2')
                      for n in range(1,11)},'missing appendix number')
    src = table('crosswalk.csv')
    need(len(src)==63 and {r['appendix'] for r in src}==set(cases),'crosswalk')
    memo = {(q['case'],q['identifier']):q for q in inputs}
    need(len(memo)==len(inputs),'duplicate drawing')
    for r in inputs:
        spec = cases[r['case']]
        need(spec['problem']==r['problem'] and source_code(spec)==source_code(r),
             'wrong target for drawing')
        need(spec['odim'] is not None and r['dimension']>=spec['odim'],
             'witness and lower bound disagree')
        if 'map' in r:
            check_map(r,memo[r['case'],r['base']])
    tally = Counter()
    stable = tight = 0
    for q in bounds:
        check_lower(q)
        case = q['case']
        ids = [r['original_id'] for r in src if r['appendix']==case
               and r['lefttosolve']==q['problem'] and r['printed_to_archive']=='123456']
        need(ids==q['source_ids'] and ids,'unmatched printed labels')
        d = q['odim']
        tally[d]+=1
        if d is None:
            need(q['rule']=='rim' and 'drawing' not in q,'negative record')
            continue
        need(memo[case,q['drawing']]['dimension']==d,'upper bound missing')
        candidates = [r for r in inputs if r['case']==case and
                      set(map(word,r['closed_masks']))==set(q['words'])]
        need(bool(candidates)==('non_degenerate_upper' in q),'closure result missing')
        if candidates:
            k = q['non_degenerate_upper']
            sel = memo[case,q['non_degenerate_witness']]
            need(sel in candidates and sel['dimension']==k and
                 min(r['dimension'] for r in candidates)==k,'bad closure certificate')
            stable+=1
            tight+=int(k==d)
    print('Finite lower-bound hypotheses and witnesses checked for all 50 cases.')
    print('Open dimensions from the arguments in PROOFS.md:',
          tally[2],'planar,',tally[3],'three-dimensional,',tally[None],'nonconvex.')
    print(stable,'codes have a closure-preserving drawing here,',tight,'at open minimum.')

if __name__=='__main__':
    verify()

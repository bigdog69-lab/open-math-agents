"""Independent core circuit check for the two local configurations.
It uses only the unweighted cores and treats each side as a formal slot.
No inference about arbitrary graph decompositions is made by this script.
"""
from itertools import combinations
from collections import defaultdict

def core(pair):
    if pair:
        # central edge and four spokes, clockwise exterior
        return 'cd ca cb dA dB'.split(), dict(L='axyzb',D='bijB',R='BuvwA',U='Apqa')
    return 'ca cb ce'.split(), dict(L='axyzb',J='bijke',K='epqra')

def circuits(edges):
    """All simple cycles up to reversal, independently of the face labelling."""
    adj=defaultdict(set)
    for a,b in edges:
        assert a!=b and b not in adj[a]
        adj[a].add(b)
        adj[b].add(a)
    def grow(path):
        a=path[0]
        for b in sorted(adj[path[-1]]):
            if b==a and len(path)>2 and path[1]<path[-1]:
                yield path
            if b>a and b not in path:
                yield from grow(path+b)
    for v in sorted(adj):
        yield from grow(v)

def check(pair):
    spokes,rim=core(pair)
    sub='cdabAB' if pair else 'cabe'
    edges=spokes+[p[i:i+2] for p in rim.values() for i in range(len(p)-1)]
    desc={}
    for ring in circuits(edges):
        steps=ring+ring[0]
        hit={n:(1 if p[:2] in steps else -1) for n,p in rim.items() if p[1] in steps}
        assert len(set(hit.values()))==1
        for n,p in rim.items():
            assert set(p[1:-1]).issubset(ring) if n in hit else not set(p[1:-1]).intersection(ring)
        label=''.join(sorted(hit))
        assert label not in desc and len(ring)%2==0
        desc[label]=(len(ring),''.join(sorted(set(sub)-set(ring))))
    forbidden={'LR'} if pair else set()
    assert set(desc)=={''.join(key) for k in range(1,len(rim)+1)
        for key in combinations(sorted(rim),k)}-forbidden
    neg={n:v for n,v in desc.items() if v[0]%4==0}
    assert neg==({'DLU':(12,'c'),'DRU':(12,'d')} if pair else {'JKL':(12,'c')})
    disjoint=[(a,b) for a,b in combinations(desc,2)
        if not (set(a)&set(b)) and set(sub)<=set(desc[a][1]+desc[b][1])]
    assert {frozenset(j) for j in disjoint}==({frozenset('LR')} if pair else set())
    print('two adjacent centres' if pair else 'one centre')
    print('sectors length sign centres_or_spoke_tips_left')
    for label in sorted(desc,key=lambda k:(len(k),k)):
        n,rest=desc[label]
        print(label,n,'-' if n%4==0 else '+',rest or 'none')
    if pair:
        assert desc['LU']==(10,'B') and desc['DR']==(10,'a')
        assert desc['D']==(6,'Aa') and desc['U']==(6,'Bb')
        assert desc['DU']==(10,'') and desc['DLRU']==(14,'cd')
        assert desc['L']==(6,'ABd') and desc['R']==(6,'abc')
        assert desc['RU']==(10,'b')
    else:
        assert desc['L']==(6,'e') and desc['JK']==(10,'')
    print('disjoint sector pairs', sorted(''.join(sorted(p)) for p in disjoint))
    print()

if __name__=='__main__':
    if not __debug__:raise SystemExit('Please enable assertions')
    check(False)
    check(True)

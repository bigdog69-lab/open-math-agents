"""Regenerate the seven distance matrices and their Lean certificates.
Expects the same inputs and uses the same face numbering as cages.py.
"""
from cages import *
from decomp import pairings

def code(t):
    return '['+', '.join(map(str,t))+']'

def site(x):
    return f'({x//3},{x%3})'

def odd_component(w,r):
    # Components of the tight pairs graph.
    unseen=set(range(12))
    while unseen:
        todo=[min(unseen)]
        unseen.remove(todo[0])
        for i in todo:
            for j in sorted(unseen):
                if w[i]+w[j]==2*r[i][j]:
                    unseen.remove(j)
                    todo.append(j)
        if len(todo)%2:return sorted(todo)
    return []

def main(inputs,out):
    result=['import Isolated','import Mathlib.Data.Fintype.Prod','',
        '/- Seven explicit pentagon distance tables from the census.',
        'The supplied generator re-reads the planar codes and reconstructs each table. -/','',
        'namespace OtherCages','open KleinSites','',
        'def idx (x : Site) : ℕ := 3 * x.1.val + x.2.val','',
        'def entries (v : List ℕ) (x : Site) := v[idx x]?.getD 0','',
        'def matrix (m : List (List ℕ)) : Metric := fun x y =>',
        '  entries (m[idx x]?.getD []) y','']
    number=0
    for line in Path('cages.txt').read_text().splitlines():
        if not (line[0].isdigit() and 'none' in line):continue
        n,i,phi=map(int,line.split()[:3])
        file=inputs/f'{n}v.pl'
        assert sha256(file.read_bytes()).hexdigest()+'  '+file.name in (base/'samples.txt').read_text().splitlines()
        g=list(parse(file))[i-1]
        d,f=dual(g)
        pent=[j for j,r in enumerate(d)if len(r)==5]
        r=distances(d,pent)
        assert len(r)==12 and all(r[i][j]==r[j][i] and (i==j)==(r[i][j]==0) for i in range(12)for j in range(12))
        w=[1+int(1 not in t) for t in r]
        mn,m=min((sum(r[x][y]for x,y in M),M)for M in pairings(tuple(range(12))))
        assert mn==phi and sum(w)%2==0
        k=sum(w)//2
        assert k<=mn<=k+1
        u=odd_component(w,r) if mn>k else []
        assert (mn==k or len(u)%2==1)
        print(n,i,'isolated',sum(w)-12,'bound',k,'odd set',u,'minimum',mn)
        label=f'c{n}_{i}'
        prefix=f'  apply Isolated.{"successor" if u else "tight"} d w'+(' s' if u else '')+f' m {k}'
        result.extend([f'namespace {label}','', 'def d : Metric := matrix',
            '  ['+',\n   '.join(code(t)for t in r)+']','',
            'def w := entries '+code(w)])
        if u:result.append('def s := entries '+code(int(j in u)for j in range(12)))
        result.extend(['def m : List Edge := '+code('('+site(x)+','+site(y)+')'for x,y in m),'',
            f'theorem certificate : IsLeast {{z | ∃ l, Perfect l ∧ pairsCost d l = z}} {mn} := by',
            prefix,'  all_goals decide +kernel','',f'end {label}',''])
        number+=1
    assert number==7
    result.append('end OtherCages')
    Path(out).write_text('\n'.join(result)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]),sys.argv[2])

"""Check the point witnesses for 17 <= k <= 29, a = k+1, by polynomial products."""
import json
from pathlib import Path
from math import comb
from hashlib import sha256
def polynomial(k,c,i):
    # [z^b] (1+z)^(k-i) sum_r (-z)^r choose(i,r) choose(k+1-c+i,r).
    coeff=[(-1)**r*comb(i,r)*comb(k+1-c+i,r)for r in range(i+1)]
    for _ in range(k-i):
        coeff=[x+y for x,y in zip(coeff+[0],[0]+coeff)]
    assert len(coeff)==k+1 and coeff[0]==1
    return coeff
def check(k,p):
    table=json.loads(p.read_bytes())
    assert len(table)==1+comb(k,2) and all(type(x)==list and len(x)<=1 and all(type(c)==int for c in x) for x in table)
    it=iter(sum(row) for row in table)
    D=next(it)
    assert D>0
    F=range(k+1)
    L=[[0]*(k+1)for _ in F]
    for b in range(2,k+1):
        for c in range(1,b):
            L[c][b]=next(it)
            L[b][c]=-L[c][b]
    assert next(it,None) is None
    def dot(c,i):return sum(u*v for u,v in zip(L[c],polynomial(k,c,i)))
    for c in range(1,k+1):
        L[c][0]=int(c==k)*D-dot(c,c)
        L[0][c]=-L[c][0]
    assert all(L[i][j]==-L[j][i] for i in F for j in F)
    rows=[D*(int(c==0)-int(c==k and i==k))+dot(c,i) for c in F for i in F]
    assert min(rows)>=0
    nz=sum(x>0 for x in rows)
    print('PASS',k,k+1,'strict',nz,'zero',len(rows)-nz,'minimum positive',min(x for x in rows if x>0),'sha256',sha256(p.read_bytes()).hexdigest())
    return nz,len(rows)-nz
def main():
    if not __debug__:raise RuntimeError("Assertions required")
    base=Path(__file__).resolve().parent
    counts=[check(k,base/(f'p{k}-{k+1}.json' if k<29 else 's29-30-1000.json')) for k in range(17,30)]
    for seq in [counts[:4],counts[4:],counts]:
        print('cases',len(seq),'strict',sum(x for x,y in seq),'zero',sum(y for x,y in seq))
if __name__=='__main__':main()

"""Examples, boundary obstructions and integer growth estimates. Python 3."""
from itertools import product
from collections import Counter
from math import comb
from fractions import Fraction as Q
from random import Random

D=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
def move(p,d):
    u,v=D[d%6]
    return p[0]+u,p[1]+v

def obstructions():
    surviving=Counter()
    for a in product(range(1,6),repeat=4):
        if sum(a)<15:continue
        v=[(0,0)]
        d=0
        for m in a:
            for _ in range(m):
                v.append(move(v[-1],d))
                d+=1
            d-=2
        if len(set(v))!=len(v):continue
        def extension(p,d,n):
            q=move(p,d)
            if q in v:return
            if n==1:yield [q]
            else:
                for e in (1,-1):
                    for w in extension(q,d+e,n-1):yield [q]+w
        for n in range(1,4):
            if any(set(w).isdisjoint(u) for w in extension(v[0],4,n)
                   for u in extension(v[-1],d,n)):
                surviving[n]+=1
                continue
            break
        else:raise AssertionError(a)
        surviving[0]+=1
    print("Surviving four-entry windows after zero to three extra edges at both ends:",
          [surviving[i] for i in range(4)])

def boundary(H):
    p=min(H,key=lambda t:(t[1],t[0]))
    initial=max(i for i in range(6)if move(p,i)in H)
    start=(p,initial);s=initial;out=[]
    while True:
        a=next(i for i in range(1,7)if move(p,s+i)in H)
        assert a>=2
        out.append(str(a-1));p=move(p,s+a);s=(s+a+3)%6
        if (p,s)==start:break
        assert len(out)<=2*len(H)
    assert len(out)==2*len(H)-2
    return ''.join(out)

def deficit(S):
    t=[int(b)-2 for b in S]
    z=0
    for r in range(1,len(t)+1):
        z+=t[r-1]
        y=z
        for i in range(len(t)):
            y+=t[(i+r)%len(t)]-t[i]
            if y<0:break
        else:return r-1
    raise AssertionError('invalid code')

def branch(j):
    return '3' if not j else '1'+'2'*(j-1)+'5'+'2'*(j-1)+'1'

def example(dirs,lengths):
    assert dirs[0]==dirs[-1]==1
    lengths=iter(lengths)
    H={(0,0),(-1,0),(-1,-1),(0,-2),(1,-2),(2,-2)}
    p=(2,-2)
    up=down=''
    branch_count=1
    for i,a in enumerate(dirs):
        if i:
            t=a-dirs[i-1]
            assert abs(t)<=1
            j=next(lengths) if t and a in (2,3) and dirs[i-1]in (2,3) else 0
            if j:
                branch_count+=1
                for k in range(1,j+1):H.add((p[0],p[1]+k*t))
            u,v=(branch(j),'1')if t>0 else ('1',branch(j))if t<0 else ('2','2')
            up+=u;down=v+down
        p=move(p,a);H.add(p)
    assert next(lengths,None)is None
    x,y=p
    H.update(((x+1,y),(x-1,y+1),(x-2,y+1),(x-2,y)))
    s='533323'+up+'151335111'+down+'12111'
    assert sum(sum(move(q,m)in H for m in range(6))==3 for q in H)==branch_count
    r=boundary(H)
    assert len(s)==len(r) and s in r+r
    assert deficit(s)==2*len(H)-7
    assert sum((s+s).startswith('51335',u) for u in range(len(s)))==1 and '53315' not in s+s
    return H,s

def decorated(X,arms):
    return example([1]*4+[2]*5+list(X)+[2]*5+[1]*4,arms)

def turns(X):
    return sum(i!=j for i,j in zip((2,)+X,X+(2,)))
def census(m):
    counts=[0]*(m+1)
    for t in range(m+1):
        for X in product((2,3),repeat=t):
            k=turns(X)
            if not k:counts[t]+=1
            else:
                for n in range(t,m+1):counts[n]+=comb(n-t+k-1,k-1)
    return counts

def grammar():
    U=10**6
    A=[[513642,171229,77935,34437],[171229,117936,51030,22670],
       [77935,51030,21712,9662],[34437,22670,9662,4299]]
    X=[[Q(n,U)for n in row]for row in A]
    S=sum(map(sum,X))
    mu=Q(233,50)
    Y=[[0]*4 for i in range(4)]
    Y[0][0]=1+S+Q(1,50000)*(1+S)**5
    for i in range(3):
        Y[i+1][0]=Y[0][i+1]=sum(X[i])
        for j in range(3):
            Y[i+1][j+1]=sum(X[i][a]*X[j][b]for a,b in product(range(3),repeat=2)if a+b<=2)
    slack=min(mu*x-y for r,s in zip(X,Y)for x,y in zip(r,s))
    print("Minimum rational slack:",slack)
    assert slack>0
    assert Q(4*26**26,20**20*6**6)<Q(24,5)**10
    assert 5**6<Q(24,5)**10
    assert 50000*233**400<240**400
if __name__=='__main__':
    obstructions()
    for k in range(14,121):
        H,_=example([1]*(k-10),[])
        assert len(H)==k
    print("Checked straight connectors at every size from 14 to 120.")
    codes=set()
    for t in range(6):
        for X in product((2,3),repeat=t):
            for arms in product(range(3),repeat=turns(X)):
                H,s=decorated(X,arms)
                assert len(H)==28+len(X)+sum(arms)
                assert s not in codes
                codes.add(s)
    print("Checked",len(codes),"distinct decorated examples.")
    R=Random(58)
    for _ in range(128):
        X=tuple(R.choices([2,3],k=R.randrange(6,40)))
        arms=R.choices(range(9),k=turns(X))
        H,s=decorated(X,arms)
        assert len(H)==28+len(X)+sum(arms)
    print("Checked 128 longer examples.")
    print("Counts by extra cells beyond 28:",census(11))
    grammar()

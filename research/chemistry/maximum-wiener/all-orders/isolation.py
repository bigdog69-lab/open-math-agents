"""Check all polynomial comparisons for the isolated-pentagon case."""
from fractions import Fraction as F
from collections import defaultdict,Counter
from math import gcd
from itertools import product
from pathlib import Path
import sys
from cylinder import frame,audit,complete,distances
from discs import caps
from ipcaps import isolated

leaders={
    (9,6):(0,0,13311,-708804),
    (10,0):(5,75,1820,-97200),
    (10,2):(1,27,12764,-754764),
    (10,4):(2,48,7328,-387864),
    (10,6):(1,27,12764,-754572),
    (10,8):(2,48,7328,-388128),
    (10,10):(5,75,1820,-95400),
    (10,12):(2,48,7328,-388296),
    (10,14):(1,27,12764,-754632),
    (10,16):(2,48,7328,-387312),
    (10,18):(1,27,12764,-754512)
}

def positive(coef,N=12000):
    # Prove positivity by checking all coefficients in n-N.
    a,b,c,d=coef
    assert a>=0 and 3*a*N+b>=0 and (3*a*N+2*b)*N+c>=0
    return ((a*N+b)*N+c)*N+d>0

def compare(path):
    # Check the complete Cartesian product independently of the C++ loops.
    masks={(0,9):[21],(0,10):[22]*6+[26]*3+[20,28,32,40],
           (1,9):[22],(2,8):[16],(5,5):[10]}
    required=set()
    for (p,q),sizes in masks.items():
        g,P,Q,t,r,s=frame(p,q)
        for a,b,i,w in product(range(len(sizes)),range(len(sizes)),range(t),range(g)):
            required.add((p,q,a,b,i,w))
    count=len(required)
    assert count==1729
    known={}
    tally=Counter()
    eq=Counter()
    for row in path.read_text().splitlines():
        p,q,a,b,r,w,X,Y,*line=map(int,row.split())
        required.remove((p,q,a,b,r,w))
        for z,c in [(a,X),(b,Y)]:
            assert known.setdefault((p,q,z),c)==c
        m=p+q
        g,P,Q,t,_,_=frame(p,q)
        N=line[::2]
        W=line[1::2]
        E=((m+3)//4+2)*t
        H=2+((m-1)*Q+t-1+t-1)//t
        n=X+Y+2*g*(2*E+r+H*t)
        step=2*m
        assert N==[n+step*i for i in range(4)] and 360<=n and max(N)<=560
        V=[6*m*y-x**3 for x,y in zip(N,W)]
        A=F(V[2]-2*V[1]+V[0],2*step**2)
        B=F(V[1]-V[0],step)-A*(2*n+step)
        C=V[0]-A*n*n-B*n
        assert all(x**3+A*x*x+B*x+C==6*m*y for x,y in zip(N,W))
        key=(m,n%step)
        tag,u,v,z=leaders[key]
        tally[key]+=1
        if p==tag:
            assert (A,B,C)==(u,v,z)
            eq[key]+=1
        else:assert positive((0,u-A,v-B,z-C))
    assert not required
    for (p,q),sizes in masks.items():
        assert sorted(known[p,q,j] for j in range(len(sizes)))==sorted(sizes)
    for (m,n),(p,a,b,c) in leaders.items():
        assert eq[m,n]==gcd(p,m)
        assert positive((0,a,b,c)) # beats n^3/(6m)
        if m==10:
            _,u,v,z=leaders[9,6]
            assert positive((1,10*u-9*a,10*v-9*b,10*z-9*c))
        print('width',m,'residue',n,'p',p,'coefficients',a,b,c,'leading',
              eq[m,n],'of',tally[m,n])
    print('PASS',count,'IPR sequences and all comparisons from order 12000.')

def print_check():
    # Separate, direct breadth-first calculation. Every graph is obtained
    # from a simple triangulated sphere and uses twelve isolated pentagons.
    A,=[f for f in caps(0,9) if isolated(f,0,9)]
    for n in [132,150,168,186,204,222,240,258,276,294,312,402,420]:
        wrong=(859*n**3+3330*n**2+10767924*n-559139976 if n%36==6
               else 863*n**3+720*n**2+11329200*n-598893696)
        assert wrong%46656==0
        y=n**3+13311*n-708804
        assert y%54==0
        roots=(186,222,258) if n%36==6 else (204,240,276)
        assert 864*y-wrong==(5 if n%36==6 else 1)*(n-roots[0])*(n-roots[1])*(n-roots[2])
        values=Counter()
        for w in range(9):
            assert (n-42)%18==0
            F=complete(0,9,(n-42)//18,A,A,w)
            assert len(F)==n
            G=audit(F)
            deg=Counter(i for f in F for i in f)
            assert all(sum(deg[i]==5 for i in f)<=1 for f in F)
            W=sum(sum(distances(G,i))for i in range(n))
            assert W%2==0
            values[W//2]+=1
        if n in (294,312,402,420):assert values=={y//54:9}
        print('order',n,'direct',sorted(values.items()),'formula in Proposition 7',wrong//46656)

if __name__=='__main__':
    assert __debug__
    compare(Path(sys.argv[1]))
    print_check()

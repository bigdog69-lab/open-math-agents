"""Cross-check the response formula against distances on complete dual spheres."""
from collections import Counter
from pathlib import Path
from random import Random
from math import gcd
from itertools import islice
from cylinder import audit,complete,frame,axial,distances,fillings
from discs import discs
from probe import dimensions,example,check_steps

def cross(p,q):
    m=p+q
    g,P,Q,t,r,s=frame(p,q)
    E,K,C,D=dimensions(p,q)
    L0=2*(D+2*t)
    R,F={},{}
    for line in Path('check-%d-%d.txt'%(p,q)).read_text().splitlines():
        w=line.split()
        if w[0]=='response':
            z,idn,*u=map(int,w[1:])
            R[z]=(idn,u)
        if w[0]=='free':
            F[int(w[1])]=list(map(int,w[2:]))
    assert len(R)==3 and sorted(F)==list(range(L0,L0+2*t))
    assert 0 in R and 1 in R
    pair={k:A for k,A in enumerate(discs(p,q)) if k in R}
    assert set(pair)==set(R) and all(len(A)==R[k][0] for k,A in pair.items())
    n=units=0
    for v in range(2*t):
        for j,left in enumerate(sorted(R)):
            right=sorted(R)[(j+1)%3]
            A,B=pair[left],pair[right]
            a,d=len(A),len(B)
            for w in range(g):
                # Sample all phases, every twist, and all three end responses.
                if j!=(v+w)%3:
                    continue
                old=None
                for pad in (0,1):
                    L=L0+v+2*pad*t
                    rot=(w+2*pad*(s-r))%g
                    eta=2*p+2*g-2*g*L-m
                    sigma=((r-s)*(L+t-1)+t*rot-1)%m
                    G=audit(complete(p,q,L,A,B,rot))
                    n+=1
                    # Cut at the original rim bonds. Separated cap vertices
                    # are retained as isolated rows but never visited.
                    lo=a
                    hi=len(G)-d
                    assert hi-lo==2*g*L
                    LL=[[y for y in row if y<hi]for row in G]
                    GG=[[y for y in row if lo<=y<hi]for row in LL]
                    def total(H,x,size):
                        vm={x:0}
                        queue=[x]
                        for u in queue:
                            for z in H[u]:
                                if z not in vm:
                                    vm[z]=vm[u]+1
                                    queue.append(z)
                        assert len(queue)==size
                        return sum(vm.values())
                    V,_=axial(p,q,L,a)
                    gains=set()
                    full={}
                    for i in range(D+t+pad*t,D+2*t+pad*t):
                        for l in range(g):
                            for c in (0,1):
                                k=((r-s)*i+t*l-c)%m
                                H=2*g*i+c*(q-p)
                                x=V(i,l,c)
                                T=sum(distances(G,x))
                                U=total(LL,x,hi)
                                Z=total(GG,x,hi-lo)
                                assert 4*(m*(U-Z)-a*H)==R[left][1][k]
                                assert 4*(m*(T-U)+d*(eta+H))==R[right][1][(sigma-k)%m]
                                F0=4*m*Z-(2*H+eta)**2
                                gains.add(F0-F[L0+v][k])
                                val=(2*H+eta+a-d)**2+F0+R[left][1][k]+R[right][1][(sigma-k)%m]
                                assert 4*m*T==val-2*eta*(a+d)-(a-d)**2
                                full[k,c]=T
                                units+=1
                    assert len(gains)==1 and len(full)==2*m
                    if pad:
                        delta={full[k]-old[k] for k in old}
                        # The two caps add a further 2(a+d) beyond the free strip.
                        assert len(delta)==1 and gains=={4*m*(next(iter(delta))-2*(a+d))}
                    else:
                        assert gains=={0}
                        old=full
    assert n==4*m and units==8*m*m
    print('response check',p,q,'graphs',n,'positions',units)

def other_checks():
    p,q=1,7
    C=list(fillings(p,q,55))
    assert example(p,q,295,C[8],C[20],detail=True)[-1]==626
    assert check_steps(p,q,295,C[8],C[20],0)==(194,626,616)
    print('PASS 194 steps in the example, 616 distinct transmissions')
    rng=Random(320)
    stats=Counter()
    for p,q in ((1,7),(1,5),(2,5),(2,6),(3,6),(4,4),(5,5),(4,8),
                (6,6),(6,12),(7,7),(8,8),(2,9),(5,8)):
        Q=list(islice(fillings(p,q,60),110))
        g,_,_,t,_,_=frame(p,q)
        D=dimensions(p,q)[3]
        for _ in range(28):
            A=rng.choice(Q)
            B=rng.choice(Q)
            L=2*D+6*t+rng.randrange(2*t)+abs(len(A)-len(B))//(2*g)
            twist=rng.randrange(g)
            row=example(p,q,L,A,B,twist)
            stats[row[0] if row else 'outside basic test']+=1
    assert sum(stats.values())==392
    print('PASS 392 sample graphs, by basic test',*sorted(stats.items()))

if __name__=='__main__':
    assert __debug__
    extra=[(p,m-p) for m in range(5,20) for p in range(1,m//2+1)
           if gcd(2*gcd(p,m),m) not in (1,2,3,4,6,8,12)]
    assert extra==[(5,5),(7,7),(5,10),(8,8),(9,9)]
    for p,q in extra:
        cross(p,q)
    other_checks()
    print('PASS cross-checks')

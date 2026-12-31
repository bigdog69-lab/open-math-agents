"""Small finite verifications for layers, turns, and wide strips."""
from itertools import product,combinations
from fractions import Fraction as F

# The small polygon bounds and the layer size forced by two balls.
M=[0,0,0,1,2,5]+[m*m-20 for m in range(6,16)]
def width(v,limit=9):
    for i in range(3,limit+1):
        if v<=M[i]:return i
    return limit+1

def discs():
    # Maximize the sum for a union of blocks of total perimeter at most j.
    cost=[0]*16
    for j in range(3,16):
        cost[j]=max([cost[j-1]]+[M[u]+cost[j-u] for u in range(3,j+1)])
        for u in range(3,j):
            assert M[u]+M[j+2-u]<=M[j]
        if j>=6:assert 2*j-1+cost[j-1]<=M[j]
    assert [M[i]for i in range(3,10)]==[1,2,5,16,29,44,61]
    print('Disc bounds',*M[3:])

def positions():
    def level(n,j):
        i=j%n
        return min(i,n-i)
    for n in [8,9,10]:
        h=4 if n<10 else 5
        chords={(i,j)for i,j in combinations(range(n),2) if j-i in (h,n-h)
                 and abs(level(n,i)-level(n,j))<=1}
        assert chords=={8:{(2,6)},9:{(2,6),(3,7),(2,7)},10:{(2,7),(3,8)}}[n]
    for n in (9,10):
        for shift in range(n):
            L=[level(n,shift+i)for i in (0,3,6)]
            assert max(L)-min(L)>2
    good=set()
    for shift in range(10):
        places=[(shift+i)%10 for i in (0,3,5,8)]
        a,b,c,d=[level(10,j)for j in places]
        if abs(a-b)<=2 and abs(c-d)<=2 and max(a,b,c,d)-min(a,b,c,d)<=3:
            good.add(tuple(sorted(places)))
    assert good=={(1,3,6,8),(2,4,7,9)}
    print('Chord and interior attachment positions verified.')

def layer_box():
    # The universal ball bounds for eccentricity at least thirteen.
    F0=[1,4,10]
    for i in range(3,11):F0.append(F0[-1]+width(F0[min(i-1,13-i-1)]))
    assert F0==[1,4,10,16,22,29,36,43,50,56,62]
    end=[width(x) for x in F0]
    assert end==[3,5,6,6,7,7,8,8,9,9,10]
    assert sum(j*(10-n)for j,n in enumerate(end,1))==127
    N=0
    for p,r,u in product(range(4),range(4),range(7)):
        A=[1,4,10,19-p]
        for z in [12-2*p-r,15-7*p-2*r-u]+[0]*5:
            A.append(A[-1]+max(z,width(A[-1])))
        assert A[4]<=31 and A[10]>=62
        d=[10-y+x for x,y in zip([0]+A,A)]
        z=sum(d)-16
        h=2+sum(i*v for i,v in enumerate(d))
        assert 0<=z<=min(24,14*p+5*r+2*u) and h>=5*z
        N+=1
    assert N==112 and 60*(14+5)+120*2==1380
    for x in range(4): # four evaluations suffice for cubic identities
        n=x+218
        target=n**3+15*n*n+1068*n-22788
        upper=n*(n+11)**2+2580*n+1380*(2*n-54)
        assert 10*target-9*upper==135638+83175*x+606*x*x+x**3
    print('Ball bounds',*F0,'and',N,'near-end triples verified.')

def sorting():
    # Count directed exchanges when sorting at the best cyclic cut.
    maxcost=0
    for m in range(3,10):
        for p in range(1,1+m//2):
            q=m-p
            cost=(q*(p-1))//2
            for locs in combinations(range(m),p):
                W=[int(i in locs) for i in range(m)]
                def inv(start,swap):
                    U=W[start:]+W[:start]
                    return sum((U[i],U[j])==swap for i,j in combinations(range(m),2))
                for V in [[inv(i,(0,1)) for i in locs],
                          [inv(i+1,(1,0)) for i in locs]]:
                    assert 2*sum(V)==p*q*(p-1) and min(V)<=cost
            assert 109-4*cost-2*m>M[m]
            maxcost=max(maxcost,2*cost)
    assert maxcost==14
    print('Sorting exchange bound',maxcost)

def wide():
    balls=[1,4,10]
    while balls[-1]<=M[15]:balls.append(balls[-1]+width(balls[-1],15))
    far=[width(x,15) for x in balls[:-1]]
    assert len(far)==22 and sum(16-i for i in far)==134
    N=12000
    assert 60*(N+141)**2<64*N**2
    print('No short split through 15. Balls',*balls,'total one-side deficit',134)
    for m in range(11,16):
        B=M[m]+2*m+2*m*((m+3)//4+2)
        # The ratio of each lower-order term to the cubic decreases with n.
        assert F(1,6*m)+F(m+3,2*N)+F(2*B*(B+2),N*N)<F(1,60)
        print('Rim',m,'end size at most',B)

if __name__=='__main__':
    assert __debug__
    discs()
    positions()
    layer_box()
    sorting()
    wide()
    print('PASS finite layer and strip bounds.')

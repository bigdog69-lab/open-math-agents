"""Twist symmetries, complexity and diameter for isolated pentagons."""
from math import gcd
from cylinder import audit, complete, distances, frame
from discs import caps

from ipcaps import isolated
from isolation import leaders
from interior import canonical
from collections import Counter,defaultdict

def check(p,q,rho,w):
    # Add j free bands after padding each end by H-1 bands.
    m=p+q
    g,P,Q,t,r,s=frame(p,q)
    A,=[f for f in caps(p,q) if isolated(f,p,q)]
    E=((m+3)//4+2)*t
    H=2+((m-1)*Q+t-1+(t-1))//t
    c=H-1
    start=E+c*t
    b=2*m
    n0=2*g*(2*start+rho)+2*len(A)
    graphs=0
    def measure(j):
        nonlocal graphs
        L=2*start+rho+j*t
        F=complete(p,q,L,A,A,(w+j*(s-r))%g)
        G=audit(F)
        Y=[distances(G,i)for i in range(len(G))]
        W=[sum(Z)for Z in Y]
        D=max(map(max,Y))
        n=len(G)
        assert n==n0+b*j
        tp,a,b1,c1=leaders[m,n%(2*m)]
        assert tp==p and sum(W)*(3*m)==n**3+a*n*n+b1*n+c1
        graphs+=1
        def zone(below,above,offset=0):
            return [len(A)+2*(i*g+(a+offset*(s-r))%g)+u
                    for i in range(below,above)for a in range(g)for u in range(2)]
        left=list(range(len(A)))+zone(0,start+rho)
        right=zone(L-start,L,j)+list(range(n-len(A),n))
        bands=[zone(start+rho+i*t,start+rho+(i+1)*t,i)for i in range(j)]
        end=left+right
        assert set(end+sum(bands,[]))==set(range(n))
        assert n0==len(end) and all(len(band)==b for band in bands)
        if j==0:
            # An unpadded end-to-end pair attains the diameter.
            right0=n-len(A)-2*g*E
            assert max(max(row[right0:]) for row in Y[:len(A)+2*g*(E+rho)])==D
        return [W[i]for i in end],[[W[i]for i in band]for band in bands],D

    U,_,D0=measure(0)
    V,C,D1=measure(1)
    _,F,D2=measure(2)
    assert D2-2==D1==D0+2
    outer=[(v-u-b,u)for u,v in zip(U,V)]
    inner=[(z-h-b,y-h-b,h) for h,y,z in zip(C[0],F[0],F[1])]
    # Confirm the predicted polynomials at three additional lengths.
    for j in (3,4,7):
        Y,B,D=measure(j)
        assert D==D0+2*j
        assert Y==[b*j*j+a*j+x for a,x in outer]
        for i,Z in enumerate(B):
            k=j-1-i
            assert Z==[b*(i*i+k*k)+a*i+d*k+x for a,d,x in inner]

    # For a fixed j, remove the same affine-quadratic expression from
    # eight times b times every transmission, leaving X^2 + K.
    S,={x+y for x,y,z in inner}
    Q0=sorted(set((8*b*z-(x-y)**2,x-y)for x,y,z in inner))
    R0=sorted(set((8*b*v-4*b*b+4*b*S-(2*u+2*b-S)**2,2*u+2*b-S)for u,v in outer))
    span=max(k for k,_ in Q0+R0)-min(k for k,_ in Q0+R0)
    edge=max(2*b+max(abs(x)for _,x in Q0),-min(z for _,z in R0))
    step=len({(k,(sign*x)%(4*b))for k,x in Q0 for sign in (-1,1)})
    def count(j):
        I={(k,abs(4*b*i-2*b*(j-1)+x))for i in range(j) for k,x in Q0}
        O={(k,abs(2*b*j+x))for k,x in R0}
        return len({x*x+k for k,x in O|I})
    assert S%2==0 and all(x%2==0 for k,x in Q0+R0)
    assert 18<=b<=20 and 4*(2*b*500-128)-4>68000
    assert span<=68000 and edge<=128
    assert n0+b*499<12000
    C=count(500)-250*step
    assert step%2==0
    for j in range(500,504):
        # Recount directly from the padded-end and middle polynomials.
        raw={b*j*j+a*j+x for a,x in outer}
        for i in range(j):
            k=j-1-i
            raw.update(b*(i*i+k*k)+a*i+d*k+x for a,d,x in inner)
        assert len(raw)==count(j)==C+step*j//2
    row=(p,q,rho,n0,D0,S,span,C,step//2)
    print(*row,'twist',w,flush=True)
    return row
rows=[
    (0,9,0,546,61,1128,56160,47,1),
    (1,9,1,646,67,1368,67264,301,9),
    (1,9,5,654,68,1384,67552,305,9),
    (1,9,7,658,69,1392,67360,274,7),
    (1,9,9,662,69,1400,67328,306,9),
    (2,8,0,592,62,1288,38960,147,5),
    (2,8,1,596,62,1296,38928,149,5),
    (2,8,3,604,63,1312,39024,151,5),
    (2,8,4,608,63,1320,39312,151,5),
    (5,5,0,460,49,1060,12784,24,1),
    (5,5,1,470,50,1080,12144,25,1)
]
def rotations(p,q,A):
    m=p+q
    t=m//gcd(p,q)
    def rotate(a,b):
        B=[tuple((a*x+b)%m if x<m else x for x in f)for f in A]
        return canonical(m,B)==canonical(m,A)
    if p:
        assert rotate(1,t)
        return
    assert (p,q)==(0,9)
    assert {(a,b)for a in (1,-1)for b in range(9)if rotate(a,b)}=={
            (a,b)for a in (1,-1)for b in (0,3,6)}
    for w in range(9):
        faces=complete(0,9,8,A,A,w)
        nbr=defaultdict(set)
        for f in faces:
            for v in f:nbr[v].update(set(f)-{v})
        pent={v for v,Z in nbr.items() if len(Z)==5}
        assert len(pent)==12
        centers=[]
        for v,Z in nbr.items():
            ball={v}|Z|set().union(*(nbr[a]for a in Z))
            if len(ball&pent)>=6:
                sphere=ball-({v}|Z)
                centers.append(v)
                assert sphere==set(range(9)) or sphere==set(range(72,81))
        assert set(centers)=={89,90}
    # A further finite check directly using marked cap vertex labels.
    deg=Counter(i for f in A for i in f)
    assert {i for i,n in deg.items() if n+(3 if i<m else 0)==5}=={0,3,6,10,12,15}
    assert {x for f in A if 13 in f for x in f}==set(range(9,16))

def short():
    A,=[f for f in caps(0,9) if isolated(f,0,9)]
    for L in range(8,21):
        n=42+18*L
        for w in range(9):
            G=audit(complete(0,9,L,A,A,w))
            Y=[distances(G,i) for i in range(n)]
            assert max(map(max,Y))==2*L+5
            assert 27*sum(map(sum,Y))==n**3+13311*n-708804
        print(n,'all twists',(n**3+13311*n-708804)//54,2*L+5,flush=True)

if __name__=='__main__':
    assert __debug__
    short()
    verified=[]
    for p,q in ((0,9),(1,9),(2,8),(5,5)):
        m=p+q
        A,=[f for f in caps(p,q) if isolated(f,p,q)]
        rotations(p,q,A)
        for i in range(m//gcd(p,q)):
            if leaders[m,(2*len(A)+2*i*gcd(p,q))%(2*m)][0]!=p:continue
            row,={check(p,q,i,w) for w in range(3 if not p else 1)}
            verified.append(row)
    assert verified==rows
    print('PASS. Eleven IPR rows, both classes at width nine, all short cases from 186 to 402 at width nine.')

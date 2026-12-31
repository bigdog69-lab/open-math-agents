"""Wiener complexity and diameter of the maximizers, with exact finite checks."""
from math import gcd
from cylinder import audit, complete, distances, frame
from discs import caps

def expected(p,n):
    """Return the predicted values of W, complexity and diameter."""
    if p==0:
        assert n%10==0
        z=n**3+1175*n-20100
        assert z%30==0
        return z//30,n//10,n//5-1
    if p==3:
        assert n%6==2
        z=n**3+27*n*n+156*n-4352
        k=(n+4)//6
        c,d=(k+1)//2,k+1
    elif p==2:
        assert n%12 in (0,4)
        z=n**3+24*n*n+336*n-(7192 if n%12 else 7128)
        c,d=n//4-int(n%12==4),n//6+1+int(n%12==4)
    else:
        assert p==1 and n%12 in (6,10)
        z=n**3+15*n*n+1068*n-(22788 if n%12==6 else 22756)
        c=(5*n+54)//12 if n%12==6 else (n+82)//4
        d=n//6+1+int(n%12==10)
    assert z%36==0
    return z//36,c,d

def check(p,q,rho):
    # Add j free bands after padding each end by H-1 bands.
    m=p+q
    g,P,Q,t,r,s=frame(p,q)
    A,=caps(p,q)
    E=((m+3)//4+2)*t
    H=2+((m-1)*Q+t-1+(t-1))//t
    c=H-1
    start=E+c*t
    b=2*m
    n0=2*g*(2*start+rho)+2*len(A)
    graphs=0
    def measure(j,twist=0):
        nonlocal graphs
        L=2*start+rho+j*t
        F=complete(p,q,L,A,A,(twist+j*(s-r))%g)
        G=audit(F)
        Y=[distances(G,i)for i in range(len(G))]
        W=[sum(Z)for Z in Y]
        D=max(map(max,Y))
        n=len(G)
        assert n==n0+b*j
        assert (sum(W),len(set(W)),D)==tuple(x*y for x,y in zip((2,1,1),expected(p,n)))
        graphs+=1
        if j<0 or twist:return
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

    # Direct tests down to the first eligible order, including all twists.
    low=50 if m==5 else 218
    first=(low-n0+b-1)//b
    assert first<=2 and low<=n0+b*first<low+b
    for j in range(first,4):
        for w in range(g):
            if j<0 or w:measure(j,w)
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
    assert span<=6000
    assert max(abs(x) for k,x in Q0)<=48
    assert min(x for k,x in R0)>=-24
    step=len({(k,(sign*x)%(4*b))for k,x in Q0 for sign in (-1,1)})
    for j in range(162):
        n=n0+b*j
        _,C,D=expected(p,n)
        assert D==D0+2*j
        assert expected(p,n+2*b)[1]-C==step
        absolute=2*b*j
        I={(k,abs(4*b*i-absolute+2*b+x))for i in range(j) for k,x in Q0}
        O={(k,abs(absolute+x))for k,x in R0}
        values={x*x+k for k,x in O|I}
        assert len(values)==C,(p,q,rho,n,C,len(values))
        if j in (0,1,2,9,160,161):
            bulk=4*b*b*(j-1)**2+4*b*S*(j-1)
            raws={b*j*j+a*j+x for a,x in outer}
            for i in range(j):
                k=j-1-i
                raws.update(b*(i*i+k*k)+a*i+d*k+x for a,d,x in inner)
            assert values=={8*b*x-bulk for x in raws}
    print('rim',p,q,'rho',rho,'order',n0,'diameter',D0,'S',S,'K range',span,
          'step',step,'direct',graphs,flush=True)
    return graphs

def verify_rotations():
    for p,q in [(0,5),(3,3),(2,4),(1,5)]:
        A,=caps(p,q)
        m=p+q
        t=m//gcd(p,q)
        def rotate(i):return (i+t)%m if i<m else i
        assert {tuple(sorted(map(rotate,face))) for face in A}=={tuple(sorted(face)) for face in A}

if __name__=='__main__':
    assert __debug__
    verify_rotations()
    rows=[(0,5,0),(3,3,0),(3,3,1),(2,4,1),(2,4,2),(1,5,3),(1,5,5)]
    N=sum(check(*row)for row in rows)
    print('PASS. Direct graph tests',N,'and',len(rows)*162,'exact complexity counts.')

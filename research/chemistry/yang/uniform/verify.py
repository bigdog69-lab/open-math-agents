"""Product verifier for odd splits with either input repeated.
See ../TwentyFourParticles.md. Use the earlier general-purpose routines for
table enumeration, harmonic kernels and interval arithmetic.
"""
from pathlib import Path
from fractions import Fraction as F
import sys,json,gzip,hashlib,gc,time
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'rays'))
from raybase import Moment,Y,primitive,fmpz_mat,fmpz_poly,comb,invC,inds,test_polys,shapes,signature,mf,sym,np,cache
from rayharm import (Channel,setting,sparseM,newH2,signs,size,interpolate,clear,divisible,transformed)
import raygram,raynull

def kept(a):
    low=min(a.p,a.q)
    return [i for i,t in enumerate(a.reps) if low not in (t[2],t[5],t[6],t[7])]

def Ypol(a,b,base):
    if a>b:return Ypol(b,a,base)
    A=comb(a//2+b//2,a//2)
    B=1
    for i in range(1,a//2+1):
        A*=fmpz_poly([base-a-b+2*i,1])
        B*=fmpz_poly([base-2-a+1+2*i,1])
    A,B=fmpz_poly([1])*A,fmpz_poly([1])*B
    assert F(int(A[0]),int(B[0]))==Y(a,b,base),(a,b,A,B)
    return A,B
def polyset(a):
    tags,kind=('VZU' if a.p<=a.q else ''),'C'
    assert a.p%2==a.q%2==1 and a.p+a.q<=a.d
    p,q=a.p,a.q
    target,den=Ypol(p,q,a.d)
    T=a.c(p-1,2)
    V=sum((-1)**k*(p-k)*a.c(k)for k in range(p))
    U=-a.at(lambda t:int(t==(0,1,p-1,1,p-1,0,p-1,0,q-p+1)))
    Z=a.at(lambda t:int(t[0]==1 and t[1]==0 and t[3]==0))
    def pair(f,g,A,B):
        D=A.gcd(B)
        A,B=A//D,B//D
        return np.array([int(A[j])*f-int(B[j])*g for j in range(1+max(A.degree(),B.degree()))],dtype=object)
    h=q-p+1
    if 'V' in tags:
        Yv,Hv=Ypol(2*p-1,h,a.d)
        yield 'V',pair(V,T,Yv*den,target*Hv)
    if 'U' in tags:yield 'U',np.array([T-U],dtype=object)
    if 'Z' in tags:yield 'Z',pair(T,Z,*Ypol(p,h,a.d))
    for i in (1,2):
        B=[pair(a.h(k,i),a.c(k,i),den,target)for k in range(p+1)]
        for k in range(1,(p//2+1 if i==1 else min(p,q))):
            yield (i,k),B[k]
        if 'C'in kind:
            for j,v in enumerate(invC(min(p,a.m[i]),max(p,a.m[i]))):
                if i==1 and j%2==0:continue
                yield ('C',i,j),sum(z*w for z,w in zip(v,B))
    yield 'goal',pair(a.F,a.one,den,target)

def scalars(a):
    keep=kept(a)
    seen=set()
    for key,B in polyset(a):
        C=B[:,keep]
        if not C.any():continue
        C=primitive(C)
        code=tuple(C.flatten().tolist())
        if code in seen:continue
        seen.add(code)
        yield key,1,[fmpz_mat([row])for row in C.tolist()]
    assert key=='goal' and C.any()

def fixed(a,plan):
    # Pair the matrix coefficients of harmonic vectors with the moment
    # polynomial, then apply the integer congruence and a positive rescaling.
    p,q=a.p,a.q
    keep=kept(a)
    n=len(keep)
    ix={h:i for i,h in enumerate(keep)}
    loc={signature(a.m,t):(ix[i],s*mf(t))for t,(i,s)in a.O.items()if s and i in ix}
    shapes_here={(-1,h,v,u):(di,dj,r)for h,v,u,di,dj,r in shapes(a.m)}
    for key,W,scale in plan:
        key=tuple(key)
        _,h,v,u=key
        di,dj,r=shapes_here[key]
        assert type(scale) is int and scale>0
        assert W and all(len(w)==r+1 and all(type(x)is int for x in w)for w in W)
        raw=[]
        for i,j,terms in test_polys(h,di,dj,r):
            row=[0]*n
            for t,b in terms.items():
                if t in loc:
                    l,z=loc[t]
                    row[l]+=int(b)*z
            raw.append(row)
        V=fmpz_mat([[w[i]*y[j]+(i!=j)*w[j]*y[i] for i,j in inds(r+1)]
                    for b,w in enumerate(W)for y in W[b:]])
        H=V*fmpz_mat(raw)
        Q=H/scale
        assert Q*scale==H
        yield key,len(W),[Q]
    sym.cache_clear()

class Inverse(Channel):
    def __init__(self,p,q,mode,base):
        assert mode in (0,2) and 2*p+q<=base
        self.p,self.q,self.mode=p,q,mode
        a=Moment(p,q,2*(p+q))
        self.keep=kept(a)
        T,G,H=sparseM(p,q) if mode==0 else newH2(p,q)
        self.T,self.G,self.H=T,G,H
        self.m,self.b,self.g=setting(p,q,mode)
        self.Z=self.m+self.b-self.g
        self.lo=max(0,self.Z)
        self.hi=self.m+self.b
        self.J=list(range(self.lo,self.hi+1))
        self.parts={j:[s for s in H if s[0]==j]for j in self.J}
        self.U={}
        self.S={}
        self.R={}
        self.B={}
        now=time.time()
        for j,ls in zip(self.J,G):
            S=self.parts[j]
            F=fmpz_mat([[H[s][r,t,0].get(m,0)for m in ls]for s in S for r,t in inds(s[3]+1)])
            assert F.nrows()==len(ls)==F.ncols()
            X,k=F.transpose().inv().numer_denom()
            assert k>0 and F.transpose()*X==fmpz_mat([[k if i==r else 0 for i in range(len(ls))] for r in range(len(ls))])
            self.U[j]=(X,int(k))
            self.S[j]=(signs(a,mode,T,ls,self.keep),1)
            self.R[j]={}
            for j0 in range(self.lo,j):
                Fs=self.parts[j0]
                L=[]
                for i in range(1+min(j-j0,max(s[3]for s in Fs))):
                    rows=[]
                    for s in Fs:
                        E=H[s]
                        for r,t in inds(s[3]+1):
                            D=E.get((r,t,i),{})
                            rows.append([D.get(m,0)for m in ls])
                    L.append(fmpz_mat(rows).transpose())
                ix=0;groups=[]
                for s in Fs:
                    t=size(s)
                    groups.append((s,[fmpz_mat(u.nrows(),t,[u[row,k]for row in range(u.nrows())for k in range(ix,ix+t)])for u in L[:s[3]+1]]))
                    ix+=t
                self.R[j][j0]=groups
        print('ready',p,q,mode,len(T),len(self.keep),round(time.time()-now,2),flush=True)

def evalpoly(A,t):
    v=0
    for x in reversed(A):v=v*t+x
    return v

def translate(A,t):
    if t==0:return A
    # Re-expand at the chosen minimum dimension.
    R=[]
    for k,Z in enumerate(A):
        X=Z
        for j in range(k+1,len(A)):
            X=X+A[j]*(comb(j,k)*t**(j-k))
        R.append(X)
    return R

def complemented(a,mode,plan,base):
    assert type(mode)is int and mode in (0,2)
    c=Inverse(a.p,a.q,mode,base)
    wanted=[(j,h,v,k,tuple(I),tuple(J))for (j,h,v,k,I,J),*rest in plan]
    samples={s:[] for s in wanted}
    assert len(samples)==len(plan) and set(wanted)<=set(c.H)
    degree=max(h+v for j,h,v,k,I,J in samples)
    for step in range(degree+2):
        M=c.decomp(base+step)
        for s in wanted:
            if step<=s[1]+s[2]+1:samples[s].append(M[s])
        if step%5==0:print("  inversion at",base+step,flush=True)
    del c,M
    for s,(_,V,D,U,scale) in zip(wanted,plan):
        values=samples.pop(s)
        # The Fischer/cofactor argument bounds the degree by h+v.
        # One additional check is included to catch implementation errors.
        C,L=interpolate(base,values[:-1])
        assert L>0
        extra,w=values[-1]
        X=C[-1]
        for Y in reversed(C[:-1]):X=X*(s[1]+s[2]+1)+Y
        assert X*w==extra*L
        R,g=clear(C)
        A=divisible(R,D)
        assert V and all(len(B)==len(V[0])>0 for B in V)
        assert all(len(row)==s[3]+1 and all(type(x)is int for x in row)for B in V for row in B)
        Z=transformed(A,np.array(V,dtype=object))
        T,b=clear(divisible(Z,U))
        assert b==scale and b>0
        # Positive divisors at negative arguments between the minimum dimension
        # and the start of harmonic interpolation, checking the even lattice.
        for t in range(a.d-base,0,2):
            assert evalpoly(D,t)*evalpoly(U,t)>0
        yield (s,mode),len(V),translate(T,a.d-base)

def dimension_checks(A,D,cert):
    if 'isolated' not in cert:
        raynull.proof_charts(A,D,cert)
        return
    level,bits=cert['level'],cert['bits']
    T=cert['T']
    assert type(T)is int and T>0
    sizes=cert['sz']
    end=F(0)
    for chart in cert['charts']:
        left,right=raynull.check_chart(A,D,level,bits,chart,sizes)
        assert left==end
        print("Exact residual and positive weights:",left,"to",right,flush=True)
        end=right
    m=len(A)-1
    for h,(r,Q) in enumerate(cert['isolated']):
        # Evaluate the homogeneous polynomial exactly at T/(T+2h).
        H=A[-1]*T**m
        for i in range(m):
            H+=A[i]*(T**i*(2*h)**(m-i))
        den=D*(T+2*h)**m
        assert raynull.check_chart([H],den,level,bits,[0,1,r,[Q]],sizes)==(0,1)
        print("Exact residual and positive weights at dimension",cert['minimum']+2*h,flush=True)
    assert F(T,T+2*len(cert['isolated']))<=end

if not __debug__:
    raise RuntimeError("assertions must be enabled")

def digest(blocks):
    h=hashlib.sha256()
    for r,diag,A in blocks:
        h.update(json.dumps([int(r),[int(v)for v in diag],len(A)],separators=(',',':')).encode()+b'\n')
        for B in A:
            h.update((' '.join(str(int(x)) for x in B.entries())+'\n').encode())
    return h.hexdigest()

def formblocks(a,cert):
    # The scalar tests and their prerequisites are specified in the proof.
    yield from fixed(a,cert['fixed'])
    print("  fixed Fischer tests regenerated",flush=True)
    for mode,plan in cert['complements']:
        yield from complemented(a,mode,plan,cert['sample'])
        print("  complementary slot",mode,"regenerated",flush=True)
    yield from scalars(a)

def checked_blocks(a,cert):
    n=len(kept(a))
    # The artificial column in the rank proof must be independent. This
    # verification needs just a nonzero annihilator at each integer d=minimum+2h.
    X=cert['null']
    idx=cert['distinguished']
    assert X and all(raygram.ints(row)and len(row)==n for row in X)
    assert X[0][idx]!=0 and all(row[idx]*X[0][idx]>=0 for row in X)
    def nsamples(degree):
        vals=[[comb(h,i)for i in range(len(X))]for h in range(len(X)+degree)]
        return (fmpz_mat(vals)*fmpz_mat(X)).transpose()
    nsamples=cache(nsamples)
    blocks=[]
    for key,r,A in formblocks(a,cert):
        assert type(r)is int and r>=1 and A
        t=r*(r+1)//2
        assert all(W.ncols()==n and W.nrows()==t for W in A)
        # At h=0,...,deg(X)+deg(block), test B(2h) X(h)=0.
        S=nsamples(len(A)-1)
        W=[Z*S for Z in A]
        for j in range(S.ncols()):
            for i in range(t):
                z=0
                for R in reversed(W):
                    z=z*(2*j)+R[i,j]
                assert z==0,(key,"annihilator")
        deg=[]
        for l,(i,j) in enumerate(inds(r)):
            if i==j:
                dd=max((k for k,Z in enumerate(A)if any(Z[l,c]for c in range(n))),default=-1)
                assert dd>=0
                deg.append(dd)
        blocks.append((r,deg,A))
    assert key=='goal' and blocks[-1][0]==1
    assert digest(blocks)==cert['digest']
    print("Reconstructed",len(blocks),"blocks on",n,"variables. Annihilator identities passed.",flush=True)
    return blocks

def verify(path):
    cert=json.loads(gzip.decompress(path.read_bytes()))
    p,q=cert['p'],cert['q']
    d0,base=cert['minimum'],cert['sample']
    assert raygram.ints([p,q,d0,base]) and min(p,q)>=3 and p%2==q%2==1
    assert d0%2==base%2==0 and p+q<=d0<=base and 2*p+q<=base
    assert path.name==f'{p}-{q}.json.gz'
    print("Checking",path.name,flush=True)
    a=Moment(p,q,d0)
    blocks=checked_blocks(a,cert)
    A,D,w=raygram.polynomial(blocks,cert)
    del blocks
    gc.collect()
    print("Map width",w,"plus 1. Degree",len(A)-1,flush=True)
    dimension_checks(A,D,cert)
    raygram.gram_proof(A,D,cert['level'])
    print("PASS",p,q,"at every even dimension >=",d0,flush=True)

if __name__=='__main__':
    if len(sys.argv)<2:raise SystemExit("provide one or more *.json.gz files")
    for file in sys.argv[1:]:
        verify(Path(file))
        gc.collect()

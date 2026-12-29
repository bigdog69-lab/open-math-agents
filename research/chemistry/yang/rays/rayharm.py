"""Harmonic kernels in the complemented slots. Exact triangular inversion.
The ambient dimension is d0 in Channel.decomp. The letters a,b,c,d in
the kernel routines instead denote indeterminates in a 2 by 2 matrix.
"""
from raybase import *
from collections import defaultdict
d2=a*d-b*c
def decr(n,j):
    return prod(range(n-j+1,n+1))
def combos(m,j):
    for i in range(max(0,j-m[1]),min(j,m[0])+1):
        yield i,j-i
def rm(A,B):
    return A[0]-B[0],A[1]-B[1]
@cache
def A2(row,col):
    # [row,col] in the cofactor of a 2 by 2 matrix times col!
    # Rows and columns are each ordered 0,1.
    r,s=row;u,v=col
    return sum(((-1)**(r+u)*comb(u,i)*comb(v,r-i)*d**i*c**(r-i)*b**(u-i)*a**(s-u+i)
             for i in range(max(0,u-s),min(u,r)+1)),zero)
@cache
def X2(row,col):
    # Fixed part x_g! [row,col] after substitution, multiplied by row!*col!
    # Coefficient of total degree j still needs a factor (u-j) falling (m-j).
    r,s=row;u,v=col
    ans=zero
    for i in range(1+min(u,r)):
        for j in range(1+min(v,r-i)):
            y=comb(u,i)*comb(v,j)*decr(r,i+j)
            for k in range(1+min(u-i,s)):
                z=y*comb(u-i,k)
                for l in range(1+min(v-j,s-k)):
                    w=z*comb(v-j,l)*decr(s,k+l)*(-1)**(r+s-i-j-k-l)
                    ans+=w*a**i*b**j*c**k*d**l
    return ans
def shapes0(p,q):
    # j=v+2h, g=d-p, d>=2p+q
    for j in range(q,p+q+1):
        for h in range(min(p,j//2)+1):
            v=j-2*h
            I=tuple(max(m-h-v,0)for m in (p,q))
            J=tuple(max(h+v-m,0)for m in (p,q))
            k=v-sum(J)
            if k>=0:
                assert sum(I)+k==p+q-j
                yield j,h,v,k,I,J
def convolve(I,J,i):
    # The entries (x,y) before erasing contractions are divided powers.
    for z in combos(tuple(map(min,zip(I,J))),i):
        x,y=rm(I,z),rm(J,z)
        yield x,y,mf(z)*mf(x)*mf(y)
def entries(p,q,s):
    j,h,v,k,I,J=s
    scale=lcm(*(mf((I[0]+r,I[1]+k-r))*mf((J[0]+r,J[1]+k-r))for r in range(k+1)))
    xd=[]
    for t in range(k+1):
        plus=lambda w:(w[0]+t,w[1]+k-t)
        xd.append([list(convolve(plus(I),plus(J),i)) for i in range(k+1)])
    for r,t in inds(k+1):
        for i in range(k+1):
            R=zero
            for x,y,e in xd[r][i]:
                for z,w,g in xd[t][i]:
                    e0=e//mf(y)
                    assert scale%e0==scale%g==0
                    R=R+(scale//e0)*(scale//g)*X2(x,z)*A2(y,w)
            # Constant part before dividing by the two falling factorials.
            U=(R*(d2**(h+i))*((-1)**i*fac(i))).to_dict()
            yield r,t,i,U
def grid(p,q):
    # Monomials of A in [0,p]^2 x [0,q]^2, quotient by transpose.
    m=(p,p,q)
    tabs=sorted({(t[4],t[5],t[7],t[8])for t in tables(m)if t[5]<=t[7]},key=lambda v:(sum(v),v))
    loc={z:i for i,z in enumerate(tabs)}
    groups=[[i for i,t in enumerate(tabs) if sum(t)==j] for j in range(q,p+q+1)]
    return tabs,loc,groups
def normal(z):
    return (z[0],z[2],z[1],z[3]) if z[1]>z[2] else z
def sparseM(p,q):
    tabs,loc,groups=grid(p,q)
    H={}
    for s in shapes0(p,q):
        j,h,v,k,I,J=s
        E={}
        for r,t,i,U in entries(p,q,s):
            dic=defaultdict(int)
            for z,y in U.items():dic[loc[normal(z)]]+=int(y)
            E[r,t,i]=dict(dic)
        g=gcd(*(y for e in E.values()for y in e.values()))
        if g>1:E={t:{b:x//g for b,x in d.items()} for t,d in E.items()}
        H[s]=E
    return tabs,groups,H
def lift(p,q,t):
    i,j,k,l=t
    return sum(t)-q,p-i-k,q-j-l,p-i-j,i,j,q-k-l,k,l
def setting(p,q,mode):
    return (p,q,p) if mode==0 else (p,p,q)
def uflip(p,q,z):
    x,y,u,w=z
    return x,y,p-x-y,u,w,p-u-w,p-x-u,p-y-w,q-2*p+sum(z)
def newH2(p,q):
    m=(p,p,q)
    T=sorted({(t[0],t[1],t[3],t[4])for t in tables(m)if t[1]<=t[3]},key=lambda v:(sum(v),v))
    loc={t:i for i,t in enumerate(T)}
    L=max(2*p-q,0);G=[[i for i,z in enumerate(T)if sum(z)==j]for j in range(L,2*p+1)]
    H={}
    for j in range(L,2*p+1):
        for h in range(min(p,j//2)+1):
            v=j-2*h
            I=2*(max(0,p-h-v),);B=2*(max(0,h+v-p),)
            k=v-sum(B)
            if k<0:continue
            s=j,h,v,k,I,B
            E={}
            for r,t,i,U in entries(p,p,s):
                dic=defaultdict(int)
                for z,y in U.items():dic[loc[normal(z)]]+=int(y)
                E[r,t,i]=dict(dic)
            g=gcd(*(y for e in E.values()for y in e.values()))
            if g>1:E={t:{b:x//g for b,x in d.items()} for t,d in E.items()}
            H[s]=E
    return T,G,H
def signs(a,mode,T,J,keep):
    R=np.zeros((len(J),a.n),dtype=object)
    for i,m in enumerate(J):
        t=T[m]
        k,s=a.O[(lift if mode==0 else uflip)(a.p,a.q,t)]
        R[i,k]=s*(1 if t[1]==t[2]else 2)
    return fmpz_mat(R[:,keep].tolist())
def Drow(d0,Q,s):
    j,h,v,k,I,J=s
    t=d0+Q-j
    return prod(t+r for r in range(2-v-h,3)if r!=2-h)
def split(m,n):
    l=m.tolist()
    w=0
    for k in n:
        yield fmpz_mat(l[w:w+k])
        w+=k
    assert w==m.nrows()
def base(m,d=1):
    if d==1:return m,1
    g=gcd(d,*(int(x)for x in m.entries()))
    if g>1:
        v=m/g
        assert v*g==m
        return v,d//g
    return m,d
def size(s):return (s[3]+1)*(s[3]+2)//2
class Channel:
    def __init__(self,p,q,mode):
        assert mode in (0,2) and 2*p+q<=34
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
    def decomp(self,d0):
        answers={}
        parts={}
        for j in self.J:
            ops=[]
            for j0,U in self.R[j].items():
                for s,A in U:
                    M,k=parts[s]
                    _,h,v,r,_,_=s
                    res=decr(d0+self.Z-j0-v-h,j-j0)
                    c=d0+self.Z+1-j0-h
                    L=len(A)-1
                    den=k*res*decr(c,L)
                    assert den>0
                    W=A[-1]
                    for i in range(L):W=W+A[i]*decr(c-i,L-i)
                    ops.append((den,W,M))
            l=lcm(*(int(a)for a,b,c in ops))
            X=self.S[j][0]*l
            for z,W,M in ops:
                X-=W*M*(l//z)
            W,B=self.U[j]
            V=W*X
            d=l*B
            for s,Y in zip(self.parts[j],split(V,[size(s)for s in self.parts[j]])):
                val,b=base(Y,d)
                parts[s]=(val,b)
                co=Drow(d0,self.Z,s)
                assert co>0 and b>0
                g=gcd(co,b)
                answers[s]=val*(co//g),b//g
        return answers

def interpolate(d0,V):
    # Divide differences, then expand in d shifted by d0.
    n=len(V)-1
    b=lcm(*(int(k)for M,k in V))
    B=[M*(b//k)for M,k in V]
    C=[];f=fmpz_poly([1])
    L=fac(n)*b
    for k in range(n+1):
        Z=B[0]*(fac(n)//fac(k))
        for i,t in enumerate(f.coeffs()):
            if len(C)<=i:C.append(Z*int(t))
            elif t:C[i]+=Z*int(t)
        B=[y-x for x,y in zip(B,B[1:])]
        f*=fmpz_poly([-k,1])
    return C,L
def clear(C):
    z=0
    for X in C:z=gcd(z,*(int(u)for u in X.entries()))
    if not z:return C,1
    V=[X/z for X in C]
    assert all(X==Y*z for X,Y in zip(C,V))
    return V,z
def divisible(C,D):
    assert D and all(type(x)is int and x>=0 for x in D) and D[0]>0 and D[-1]>0
    K=len(C)-len(D)
    assert K>=0
    Q=[0]*(K+1)
    T=C.copy()
    for i in reversed(range(K+1)):
        Q[i]=T[i+len(D)-1]/D[-1]
        for j,w in enumerate(D):T[i+j]-=Q[i]*w
    assert not any(T)
    return Q
def coefUV(R,V):
    rows=[]
    n=V.shape[-1]
    for a,b in inds(len(V)):
        row=[]
        for i,j in inds(n):
            x=V[a,:,i];y=V[b,:,j]
            coef=np.convolve(x,y)
            if i==j:coef*=2
            else:coef+=np.convolve(V[a,:,j],V[b,:,i])
            row.append(coef)
        rows.append(row)
    return np.array(rows,dtype=object).transpose(2,0,1)
def transformed(A,V):
    x=coefUV(A,V)
    Y=[fmpz_mat(t.tolist()) for t in x]
    H=fmpz_mat(Y[0].nrows(),A[0].ncols())
    Z=[H]*(len(Y)+len(A)-1)
    for i,X in enumerate(Y):
        if X:
            for j,Q in enumerate(A):Z[i+j]=Z[i+j]+X*Q
    # Output entries are literal matrix entries, no doubled off diagonal.
    return Z

def complemented(a,mode,plan):
    assert type(mode)is int and mode in (0,2)
    c=Channel(a.p,a.q,mode)
    wanted=[(j,h,v,k,tuple(I),tuple(J))for (j,h,v,k,I,J),*rest in plan]
    samples={s:[] for s in wanted}
    assert len(samples)==len(plan) and set(wanted)<=set(c.H)
    degree=max(h+v for j,h,v,k,I,J in samples)
    for step in range(degree+2):
        M=c.decomp(34+step)
        for s in wanted:
            if step<=s[1]+s[2]+1:samples[s].append(M[s])
        if step%5==0:print("  inversion at",34+step,flush=True)
    del c,M
    for s,(_,V,D,U,scale) in zip(wanted,plan):
        values=samples.pop(s)
        # The Fischer/cofactor argument bounds the degree by h+v.
        # One additional check is included to catch implementation errors.
        C,L=interpolate(34,values[:-1])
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
        yield (s,mode),len(V),T

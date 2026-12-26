"""Regression controls with exact Fraction arithmetic and direct vector products."""
from fractions import Fraction as Q
import sys,random,bisect,subprocess
from pathlib import Path
S=1<<39
def parse(filename):
    seq=iter(map(int,Path(filename).read_text().split()))
    m,n,d,L,U,T=[next(seq) for _ in range(6)]
    R=[Q(next(seq),64) for _ in range(n)]
    def row():
        return [Q(next(seq),T) for _ in range(4)]
    field=[[row(),row()] for _ in range(n)]
    feat=[(next(seq),next(seq),Q(next(seq),T),[row() for _ in range(n-1)]+[[Q(0)]*4]) for _ in range(d)]
    if list(seq):raise ValueError()
    return m,R,field,feat,[Q(L,T),Q(U,T)]

def controls(filename,count=400):
    m,R,F,G,lambdas=parse(filename)
    rng=random.Random(551)
    def location():
        k=rng.randrange(len(R))
        h=R[k+1] if k+1<len(R) else Q(7)
        r=Q(rng.randint(int(R[k]*128),int(h*128)),128)
        t=Q(rng.choice([0,128,rng.randint(0,128),rng.randint(0,128),rng.randint(0,128)]),128)
        x=t*(r+Q(1,2))
        rr=r*r-(x-Q(1,2))**2
        return r,t,x,rr
    def data(r,t,x,rr):
        k=bisect.bisect_right(R,r)-1
        j=min(k+1,len(R)-1)
        w=(r-R[k])/(R[j]-R[k]) if j!=k else Q(0)
        a=2*t-1
        v=[1,a,2*a*a-1,4*a**3-3*a]
        def val(lo,hi):
            return sum((p+w*(q-p))*z for p,q,z in zip(lo,hi,v))
        b,c=[val(F[k][h],F[j][h]) for h in range(2)]
        h=[t**e*val(vals[k],vals[j]) for _,e,_,vals in G]
        return b,c,h
    def force(x,lam):return (lam/x**3-(1+lam)/x**6)/x
    def charge(a,b,sign,z):
        r,t,x,p=a
        s,u,y,q=b
        f,g,h=data(*a)
        i,j,k=data(*b)
        xp=x-sign*y
        dot=(p+q+xp**2-z)/2
        pair=(f*x-sign*i*y)*xp+g*(p-dot)+j*(q-dot)
        def end(x,p,f,g,lam):
            return sum(force((x-o)**2+p,lam)*((x-o)*(f*x-o)+g*p) for o in [Q(-1,2),Q(1,2)])
        total=max(end(x,p,f,g,L)+end(y,q,i,j,L)+(m-1)*pair*force(z,L) for L in lambdas)
        # Real parts of powers of the complex product satisfy a two-term recurrence.
        C=[Q(1),dot/(r*s)]
        P=p/r**2;D=q/s**2
        for _ in range(2):C.append(2*C[1]*C[-1]-P*D*C[-2])
        for a,b,(ell,e,w,_) in zip(h,k,G):
            total+=w*(a*a*P**ell+b*b*D**ell+2*(m-1)*a*b*C[ell]*sign**e)
        return total
    out=[]
    while len(out)<count:
        a=location();b=location();sign=rng.choice([-1,1])
        r,t,x,p=a;s,u,y,q=b
        mid=p+q+(x-y*sign)**2
        z=Q(rng.choice([1,1,Q(3,2),mid,Q(rng.randint(128,2800),128)]))
        if z<1 or (z-mid)**2>4*p*q: continue
        cost=charge(a,b,sign,z)
        v=[r*S,t*S,s*S,u*S,sign,z*S]
        if any(h!=int(h) for h in v):raise ArithmeticError()
        out.append(' '.join(map(str,[*map(int,v),-((-cost*S)//1)])))
    return '\n'.join(out)+'\n'
if __name__=='__main__':
    subprocess.run([sys.argv[1],sys.argv[2]],input=controls(sys.argv[2],int(sys.argv[3])),text=True,check=True)

"""Independent near-top counts using partial strict maps only."""
from math import comb
from collections import defaultdict
def tops(a,b,limit=4):
    assert a>=b>=3
    n=a+b-3
    # B[j] = largest assigned label in the processed part of the
    # lower order ideal of the next point in column j (inclusive).
    states={((0,)*b,0):1}
    for i in range(a):
        for j in range(b):
            future=a-i-1+b-j-1
            z=defaultdict(int)
            for (B,h),v in states.items():
                left=B[:j]; right=B[j+1:]
                u=max(B[j],B[j-1] if j else 0)
                if h<limit:
                    z[left+(u,)+right,h+1]+=v
                # Any fixed NE path of future cells through the far corner
                # has at least future - (limit-h) nonblank points.
                for c in range(u+1,min(n,n-future+limit-h)+1):
                    z[left+(c,)+right,h]+=v
            states=z
    A=[0]*(limit+1)
    for (B,h),v in states.items(): A[h]+=v
    s=a*b
    c=[sum(A[h]*comb(s-h,s-r)for h in range(r+1))for r in range(limit+1)]
    assert A[:3]==[0,0,1]
    assert c[3]==(a+b)**2-3*(a+b)+4
    assert A[4]>=2*(comb(a+b,a)-a-b-1)
    return tuple(c[2:][::-1]),tuple(A[2:][::-1])
if __name__=='__main__':
    for a,b in [(3,3),(6,4),(7,7),(8,8),(9,8),(9,9),(10,10),(12,12),(14,14)]:
        c,A=tops(a,b)
        if (a,b)==(8,8):assert c==(47773,212,1)
        print(a,b,a+b-3,c,A,c[0]-c[1]**2,flush=True)

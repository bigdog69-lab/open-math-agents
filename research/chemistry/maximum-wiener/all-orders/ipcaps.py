"""Build the ordered, marked caps at all rim types up to width ten, filtering for isolated pentagons."""
import sys
from discs import caps
from collections import Counter
from cylinder import degrees
from cylinder import frame
from math import gcd
def isolated(F,p,q):
    c=Counter(x for f in F for x in f)
    d=degrees(p,q)
    m=p+q
    W={x for x,j in c.items() if (j if x>=m else d[x]+j-1)==5}
    assert len(W)==6
    return not any(len(W.intersection(T))>=2 for T in F)

def emit(first=3,last=10):
    assert __debug__ and 3<=first<=last<=10
    print(first,last)
    for m in range(first,last+1):
        for p in range(m//2+1):
            q=m-p
            g,P,Q,t,r,s=frame(p,q)
            L=[F for F in caps(p,q) if isolated(F,p,q)]
            assert g==gcd(p,q) and r*P+s*Q==1
            assert len(L)=={(0,9):1,(0,10):13,(1,9):1,(2,8):1,(5,5):1}.get((p,q),0)
            print(p,q,r,s,len(L))
            for F in L:
                print(len(F),*(c for face in F for c in face))
if __name__=='__main__':emit(*map(int,sys.argv[1:]))

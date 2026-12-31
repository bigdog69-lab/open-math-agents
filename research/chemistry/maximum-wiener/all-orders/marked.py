"""Build the ordered, marked caps at all rim types used for the maximum."""
import sys
from discs import caps
from cylinder import frame
from math import gcd
def emit(first=3,last=9):
    assert __debug__ and 3<=first<=last<=9
    print(first,last)
    for m in range(first,last+1):
        for p in range(m//2+1):
            q=m-p
            g,P,Q,t,r,s=frame(p,q)
            L=list(caps(p,q))
            assert g==gcd(p,q) and r*P+s*Q==1
            print(p,q,r,s,len(L))
            for F in L:
                print(len(F),*(c for face in F for c in face))
if __name__=='__main__':emit(*map(int,sys.argv[1:]))

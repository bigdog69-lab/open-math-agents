"""Enumerate cap pairs, axial residues, attachments and required lengths.
The output groups are consumed in order by test.cpp.
"""
import sys
from cylinder import frame,complete
from discs import caps
from itertools import product


def cases(p,q,mode='proof'):
    g,P,Q,t,r,s=frame(p,q)
    m=p+q
    E=((m+3)//4+2)*t
    K=(m-1)*Q+t
    threshold=(K-1+t-1)//t+2
    span=list(caps(p,q))
    info=(p,q,len(span),min(map(len,span),default=0),
          max(map(len,span),default=0),E,K,threshold)
    if mode=='summary':
        yield info
        return
    # Keep both orders of the two caps. L=2E+residue+j*t.
    for ia,A in enumerate(span):
        for ib,B in enumerate(span):
            for residue,w in product(range(t),range(g)):
                if mode=='sample' and (ia+ib+w+residue)%m:
                    continue
                n0=2*g*(2*E+residue)+len(A)+len(B)
                floor=50 if m==5 else 170
                start=(floor-n0+2*m-1)//(2*m)
                end=max(start,threshold)+5
                assert n0+2*m*(start-1)<floor<=n0+2*m*start
                assert -4<=start<=end<100
                yield (p,q,ia,ib,residue,w,len(A),len(B),start,end,threshold),A,B


def graph(head,A,B,j):
    p,q,ia,ib,rho,w,a,d,start,end,threshold=head
    g,P,Q,t,r,s=frame(p,q)
    E=((p+q+3)//4+2)*t
    L=2*E+rho+j*t
    assert L>=2*t+1 and start<=j<=end
    return complete(p,q,L,A,B,(w+j*(s-r))%g)


def families():
    for m in range(3,8):
        for p in range(m//2+1):
            yield p,m-p


def write():
    assert __debug__
    for p,q in families():
        print(1,*next(cases(p,q,'summary')))
        for head,A,B in cases(p,q):
            print(2,*head)
            for j in range(head[8],head[9]+1):
                F=graph(head,A,B,j)
                print(len(F),*(x for tri in F for x in tri))
    print(-1)


if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='details':
        for p,q in families():
            rows=list(cases(p,q))
            print(*next(cases(p,q,'summary')),len(rows),sum(h[9]-h[8]+1 for h,_,_ in rows))
    else:
        write()

"""Exact finite arithmetic in the diameter argument, pages 4 to 7."""
from fractions import Fraction as F
from itertools import combinations_with_replacement as combos,product
Q={2:F(3,2),3:F(3),4:F(4)}
def lim(x,s):
    # Maximum distance from a neighbor s to a farthest vertex of x.
    if x==4:return s
    if x==3:return {2:2,3:3,4:5}[s]
    raise ValueError
def outgoing():
    a,b,c,d=[],[],[],[]
    for x,s,t in product(Q,repeat=3):
        if abs(x-s)>1 or abs(x-t)>1:continue
        u=11 if x==2 else lim(x,s)+lim(x,t)
        for r in range(3,u+1):
            y=(r-2)*Q[x]-2*(Q[s]+Q[t])
            a.append(y)
            if r<=5:assert y<=0
            if r==6:b.append(y)
    for x,s in product(Q,[3,4]):
        u=11 if x==2 else lim(x,s)+(4 if x==3 else 3)
        for r in range(4,u+1):
            y=(r-3)*Q[x]
            c.append(y)
            d.append(y-3*Q[s])
            if r<=5:assert y<=3*Q[s]
    assert list(map(max,(a,b,c,d)))==[8,4,18,6]
    print("PASS excess <=8, tied center <=4, single charge <=18, per-end excess <=6")
def incoming():
    for marked in (False,True):
        for a,b in product((1,2,3),repeat=2):
            if a+b>4 or a<b or (not marked and a>2):continue
            e=[]
            for u,v in product(combos((1,2,3),a),combos((1,2,3),b)):
                if u.count(1)>1 or v.count(1)>1:continue
                if a==3 and 1 in v:continue
                if not marked and (1 in u or 1 in v):continue
                P,Q1=[sum(F(1,i)for i in z)for z in (u,v)]
                e.append(8*P*Q1+6*P*(b==1)+6*Q1*(a==1))
            cost=max(Q[x]*(min(5 if marked else 100,t)-4) for x,t in ((2,11),(3,8),(4,7)))
            spare=32-4*((a==1)+(b==1))-cost
            assert max(e)<=spare
            print("L3 neighbor" if marked else "neither",a,b,"incoming <=",max(e),"spare >=",spare)
    # Distinct centers receiving a share have pairwise disjoint first
    # neighbor sets and pairwise disjoint last neighbor sets.
    m=[]
    for size in range(1,5):
        parts=[t for t in product(range(1,4),repeat=size)if sum(t)<=4]
        for u,v in product(parts,repeat=2):
            if all(a+b<=4 for a,b in zip(u,v)):
                m.append(4*sum(a*b for a,b in zip(u,v)))
    assert max(m)==32
    print("PASS multiple centers <=",max(m))
outgoing()
incoming()

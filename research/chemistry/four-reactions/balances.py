"""Check the normal forms before any time or velocity substitutions.
For each family use both rays of the *actual* primitive reaction flux cone.
Their coefficients are 1 and an arbitrary positive indeterminate z.
Row scaling at a positive equilibrium can be absorbed into time and k.
"""
from collections import Counter
from sympy import symbols, Poly, cancel, together, Rational
from exhaust import code, rays, key, others
from rows import row_group, load
if not __debug__:raise SystemExit("Keep assertions enabled.")
x,y,z=symbols("x y z")

def pos(value):
    n,d=cancel(value).as_numer_denom()
    for p in (n,d):
        assert p!=0 and all(v>=0 for v in Poly(p,z).all_coeffs()),value

def same(value,target):
    assert cancel(together(value-target))==0,(value,target)

def verify(R,group):
    a,b=rays(R)
    p,q=[sum((u+z*v)*r[j]*x**r[0]*y**r[1] for r,u,v in zip(R,a,b))
         for j in (2,3)]
    def P(i,j):return Poly(p,x,y).nth(i,j)
    def Q(i,j):return Poly(q,x,y).nth(i,j)
    def match(L,M,F,G):
        pos(L);pos(M)
        same(p,L*F);same(q,M*G)
    if group=="A":
        A=P(2,0);B=P(0,1);E=P(1,0);C=A+B+E
        K=Q(1,0);h=-Q(1,1)/K
        for f in (A,B,C,K,1-h):pos(f)
        if h!=0:
            pos(h)
            if E!=0:pos(-E)
        match(P(2,0)/A,K,A*x*x+E*x-(C*x-B)*y,x-(1-h+h*x)*y)
    elif group=="B":
        A=P(2,0);B=P(0,0);U=A+B;C=Q(0,0)
        pos(U);pos(B);pos(B-C)
        assert C==0 or C*2==B
        match(U/U,U/U,A*x*x+B-U*x*y,(U-C)*x*x+C-U*x*y)
    elif group=="C":
        A=P(2,0);B=P(0,1);U=A+B;E=-Q(0,1)
        pos(B);pos(U)
        if E!=0:pos(E)
        if B!=E:pos(B-E)
        match(U/U,U/U,A*x*x-(U*x-B)*y,(U+E)*x*x-(U*x+E)*y)
    elif group=="D":
        L=P(0,1);A=P(2,0)/L
        pos(1+A)
        match(L,Q(2,0),A*x*x+(1-(1+A)*x)*y,x*x-y)
    elif group=="E":
        L=P(0,0);t=P(2,0)/L;a=P(1,1)/L
        pos(t)
        assert cancel(a) in (Rational(1,2),1,2)
        match(L,Q(0,0),t*x*x-(t+1+a)*x+1+a*x*y,1-x*y)
    elif group=="F":
        L=P(0,1);t=P(2,0)/L;A=t+1;C=Q(1,0)/Q(0,1)
        assert cancel(C/A) in (1,2,3)
        pos(t)
        match(L,Q(0,1),t*x*x-A*x+y,C*x+(1-(C+1)*x)*y)
    elif group in ("G","I"):
        L=P(0,0);t=P(2,0)/L;A=t+1;K=Q(1,1)/A;a=cancel(Q(0,0)/K)
        pos(t)
        assert a in (Rational(1,4),Rational(1,2),1,2)
        match(L,K,t*x*x+1-A*x*y,A*x*y+a-(A+a)*(y*y if group=="G" else y))
    elif group=="H":
        L=P(0,2);t=P(2,0)/L;e=cancel(P(1,0)/L)
        pos(t)
        assert e in (Rational(1,2),Rational(2,3),1,2)
        match(L,Q(1,0),t*x*x+e*x-(t+1+e)*x*y+y*y,x-y*y)
    elif group=="J":
        L=P(0,2);t=P(2,0)/L;A=t+1;K=-Q(1,1)/A;e=-Q(0,2)/K
        pos(t)
        if e!=0:pos(e)
        match(L,K,t*x*x-A*x*y+y*y,A+e-A*x*y-e*y*y)
    elif group=="K":
        a=P(1,1);b=P(0,0)
        pos(a);pos(b)
        match(a/a,Q(0,0),-(a+b)*x*x+a*x*y+b,1-x*y)
    elif group=="L":
        a=Q(2,0);b=Q(0,1)
        pos(a);pos(b)
        match(P(0,1),a/a,y-x*x,a*x*x+(b-(a+b)*x)*y)
    else:raise ValueError(group)

if __name__=="__main__":
    seen=Counter()
    for row in load().values():
        label=row_group(row)
        if label in ("known","axis"):continue
        verify(code(row),label)
        seen[label]+=1
    for R,label in others().items():
        if (2,0,1,0) not in R:
            from exhaust import swap
            R=swap(R)
        verify(R,label)
        seen[label]+=1
    assert sum(seen.values())==103
    print("Family identities verified for both flux rays",dict(sorted(seen.items())))

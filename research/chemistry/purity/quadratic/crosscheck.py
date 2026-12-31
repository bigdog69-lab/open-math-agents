"""Independent exact tests of the level and word formulas.
Run with python3 -I crosscheck.py in a copy of the archive. The adjacent
file verify.py supplies the separate calculation in interval coordinates.
"""
from pathlib import Path
from runpy import run_path
from itertools import product
if not __debug__:raise SystemExit("Python assertions are required")
reference=run_path(str(Path(__file__).with_name('verify.py')))
from math import factorial as fac,comb as C,prod
from collections import defaultdict
from fractions import Fraction as F
def fall(x,n):return prod(x-j for j in range(n))
def rising(x,n):return prod(x+j for j in range(n))
def calc(k,a,x,y,until=None):
 d=y-x;s=d//2;w=d-s;t=k-y;A=t+s
 def urel(A,B):
  return F(a**(A+B),fall(a+y+d,A)*rising(a+x+1,B))
 sgn=(-1)**d
 L=F(a**w*fac(A),y*fac(t+d))*F(rising(a+y+1,d),rising(a+1,d))*F(rising(a+x+1,d),a**d)
 hmax=(w+(k-1)//2)
 E=defaultdict(F)
 for h in range(0, min(hmax+1,until)if until else hmax+1):
  N=2*h+int(d%2==0)
  for j in range(min(N+1,d)):
   for b in range(j+1):
    p=x+b;al=j-b;q=y-al
    for g in range(N-j+1):
     r=q+g;v=N-j-g
     if r>k or v>p:continue
     m=b+g-h
     c=F(y*fall(y,al)*fall(p,b)*rising(q,g)*fall(p,v)*fall(t+d,b)*fall(t+al,g)*fac(A-m),q*fac(A)*fac(al)*fac(b)*fac(g)*fac(v))
     u=s+h-j
     assert r-p+v==2*u+1
     c*=F(4*(k-r+u+1)+u,4*(k-r+u+1))
     E[h]+=sgn*(-1)**(al+v)*urel(al,b)*c
  def f(r,u):
   if r<1 or r>k:return 0
   return fall(r-1,2*u)*rising(k-r+1,u)*F(4*(k-r+u+1)+u,4*(k-r+u+1))
  ext=y*fall(y,d)*fall(t+d,w)
  u=h-w
  if u>=0:
   for j in range(1,2*u+2):
    for b in range(d+j+1):
     al=d+j-b
     if y<al:continue
     U=F(a**d*fall(a+y,al),rising(a+x+1,d)*fall(a+y+d,al))
     for g in range(2*u+2-j):
      v=2*u+1-j-g
      c=F((-1)**(b+v)*ext*f(x+b+g,u),fac(al)*fac(b)*fac(g)*fac(v))*U
      E[h]-=c
      if j==1 and u:E[h]+=c/(2*u+1)
  u+=1
  if u>=1:
   for b in range(d):
    p=x+b;al=d-1-b
    for g in range(2*u+1):
     v=2*u-g
     c=F((-1)**(b+v)*ext*f(p+1+g,u),fac(al)*fac(b)*fac(g)*fac(v)*(2*u+1)*(p+1)**2*(k-p))*urel(al,b)
     E[h]+=c
 val=L*sum(u/a**h for h,u in E.items())-int(x==0)
 return L,E,val
def words(k,a,x,y,h):
 d=y-x;s=d//2;t=k-y;A=t+s
 N=2*h+int(d%2==0)
 assert d>N and A>=1
 terms=F(0)
 for word in product(range(4),repeat=N):
  alpha,beta,gamma,v=(word.count(i)for i in range(4))
  i=j=l=n=0
  u=s+h-alpha-beta
  f=1+F(u,4*(A+h-beta-gamma+1))
  for color in word:
   if color==0:
    f*=-F((y-i)**2*a,y*(y-1-i)*(a+y+d-i))
    i+=1
   if color==1:
    f*=F((x+1+j)*(t+d-j)*a,y*(A+h-j-l)*(a+x+1+j))
    j+=1
   if color==2:
    f*=F((y+l-alpha)*(t+alpha-l),y*(A+h-j-l))
    l+=1
   if color==3:
    f*=-F(x+beta-n,y)
    n+=1
  terms+=f
 return (-1)**d*terms*y**N*rising(A+1,h)/fac(N)

def interaction(k,a,x,y):
 d=y-x;s=d//2;t=k-y;A=t+s
 assert d%2==0
 u=F(x,y);C=F(t+d,A);D=F(t,A)
 weights=[-F(1),u*C,D,-u]
 def change(anchor,partner,earlier):
  i,j,l,n=[int(z==partner and earlier)for z in range(4)]
  alpha=int(partner==0);beta=int(partner==1)
  if anchor==0:return F(i,y)-F(i,a)
  if anchor==1:return F(j,y)*C-u*j/A+u*C*(F(j+l,A)-F(j,a))
  if anchor==2:return F(l-alpha,y)*D+F(alpha-l,A)+D*F(j+l,A)
  return F(n-beta,y)
 def derivative(anchor,partner,earlier):
  # At each position write the factor as num(z)/den(z).
  # Both polynomials have degree <=2. The symmetric difference
  # at +/-1 thus gives their exact derivatives at zero, even if a
  # denominator happens to vanish away from the origin.
  i,j,l,n=[int(b==partner and earlier)for b in range(4)]
  alpha=int(partner==0)+int(anchor==0)
  beta=int(partner==1)+int(anchor==1)
  h=3
  def factor(z):
   if anchor==0:
    return -(y-z*i)**2*a,y*(y-z*(i+1))*(a+z*(y+d-i))
   if anchor==1:
    return (x+z*(1+j))*(t+d-z*j)*a,y*(A+z*(h-j-l))*(a+z*(x+1+j))
   if anchor==2:
    return (y+z*(l-alpha))*(t+z*(alpha-l)),y*(A+z*(h-j-l))
   return -(x+z*(beta-n)),y
  p,q=factor(0)
  assert F(p,q)==weights[anchor]
  plus,bplus=factor(1)
  minus,bminus=factor(-1)
  return F((plus-minus)*q-p*(bplus-bminus),2*q*q)
 for i in range(4):
  base=derivative(i,None,False)
  for j in range(4):
   for e in (0,1):
    assert change(i,j,e)==derivative(i,j,e)-base
 pair=sum((change(i,j,0)+change(i,j,1))*weights[j] for i in range(4)for j in range(4))
 B=-1+u*C*C+2*D+D*D-2*u*C-u
 R=(u*C+D)**2-u*u*C-D-2
 assert pair==B/y+R/A+(1-u*u*C*C)/a
 assert abs(pair)*y*y*A<=12*d*k

def test(k,a):
 W,_,_=reference['weights'](k,a)
 J,_=reference['coefficients'](k,a,W)
 pairs=levels=0
 for x in range(k):
  for y in range(x+1,k+1):
   value=sum(J[x][q]*C(y,q)*F(C(a-x+y+q,q),C(a+q,q))for q in range(y+1))
   L,E,V=calc(k,a,x,y)
   assert V==value,(k,a,x,y)
   if (y-x)%2==0:interaction(k,a,x,y)
   pairs+=1
   levels+=len(E)
 print('PASS',k,a,'pairs',pairs,'levels',levels,flush=True)
 return pairs,levels
if __name__=='__main__':
 num=0
 for k in (8,30,90):
  a=3*k*k+7
  for x,y in [(0,6),(1,8),(k-6,k),(k//3,k//3+5)]:
   for h in range(3):
    if 2*h+int((y-x)%2==0)>=y-x:continue
    exact=calc(k,a,x,y,h+1)[1][h]
    assert words(k,a,x,y,h)==exact
    num+=1
 print('word sums',num,flush=True)
 checks=[test(k,k*k+7)for k in list(range(2,14))+[15,17]]
 print('total pairs and levels',*[sum(z)for z in zip(*checks)])

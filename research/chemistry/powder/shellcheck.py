"""Finite checks of the short-shell arguments, independent of the Lean formalization."""
from itertools import product
from collections import defaultdict
from math import gcd,isqrt
from time import monotonic
from fractions import Fraction
def reduced(D=20,upper=26):
 # Enumerate the actual value lists from integer vectors. 50 > 26+6.
 B=50*D
 limit=isqrt((4*B)//(3*D))
 sq={D*k*k for k in range(9)}
 examples={};tot=0
 for C in range(D,upper*D+1):
  for h in range(D+1):
   S={D*x*x-h*x*y+C*y*y for x in range(-12,13) for y in range(limit+1)}
   V=tuple(sorted(i for i in S if i<=B and i not in sq))
   # x = ±12 suffices since |y|≤8 and |x-hy/(2D)|≤sqrt(50).
   if V in examples:
    assert (examples[V],(h,C))==((D,D),(0,3*D)),(examples[V],h,C)
   else:examples[V]=(h,C)
   tot+=1
 print('reduced shapes',tot,'distinct lists',len(examples),'exception only')
def checkshape(h,C,m):
 # scale coefficients by 2, normalize first coefficient to 2
 def sig(t):return min(t%m,-t%m)
 def sym(z):
  u,v=z
  return [(u%m,v%m),(-u%m,-v%m)]+([(-u%m,v%m)] if h==0 else [])+([(-u%m,(v+u)%m)] if h==2 else [])+([(v%m,u%m)] if C==2 else [])
 shells=({2,C,C+2-h} if h!=2 else {2,C,C+4})
 dirs={s: [(x,y) for x in range(-9,10) for y in range(5) if 2*x*x-h*x*y+C*y*y==s] for s in sorted(shells)}
 # Here C≤50, so |x|≤sqrt(27)+2; |y|≥5 implies at least 25*(C-1/2)>C+4.
 groups={}
 for u,v in product(range(m),repeat=2):
  if gcd(m,gcd(u,v))!=1:continue
  tag=tuple(tuple(sorted({sig(u*x+v*y) for x,y in ds})) for ds in dirs.values())
  if tag not in groups:
   orbit={(u,v)}
   while True:
    new={w for z in orbit for w in sym(z)}
    if new==orbit:break
    orbit=new
   groups[tag]=orbit
  assert (u,v) in groups[tag],(m,h,C,u,v,tag,groups[tag])
 return len(groups)
def checklabels():
 n=0;tests=0
 for m in range(1,26):
  for C in [2,3,4,6,8,12,14,18,20,30,32,48,50]:
   for h in range(3):
    n+=checkshape(h,C,m);tests+=1
 print('shape-modulus tests',tests,'label orbits',n,'no mismatch')
def exceptional():
 for m in range(1,101):
  matches=set()
  def sig(t):return min(t%m,-t%m)
  for u,v in product(range(m),repeat=2):
   if gcd(m,gcd(u,v))!=1:continue
   i={sig(u),sig(v),sig(u+v)}
   j={sig(u-v),sig(u+2*v),sig(2*u+v)}
   if len(i)==len(j)==1:matches.add((u,v,i.pop(),j.pop()))
  assert matches==({(0,0,0,0)} if m==1 else {(1,1,1,0),(2,2,1,0)} if m==3 else set())
 print('exceptional label test through modulus 100 passed')
if __name__=='__main__':
 reduced()
 checklabels()
 exceptional()

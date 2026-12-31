# Column transfer for connected, hole-free subsets of the triangular lattice.
# Each occupied interval in a column is one node, tagged by its component.
from collections import Counter
from itertools import groupby
def profiles(w):
 for m in range(1,1<<w,2):
  bits=range(m.bit_length())
  I=[]
  for v,g in groupby(bits,lambda i:(m>>i)&1):
   if v:
    a=list(g); I.append((a[0],a[-1]))
  yield tuple(I),m.bit_count()
def extend(I,T,J,s):
 r=max(T)+1
 p=list(range(r+len(J)))
 def root(x):
  while p[x]!=x:x=p[x]
  return x
 touched=0
 for (a,b),i in zip(I,T):
  for j,(c,d) in enumerate(J):
   if c+s<=b and d+s>=a-1:
    touched|=1<<i
    u=root(i);v=root(j+r)
    if u==v:return
    p[v]=u
 if touched!=(1<<r)-1:return
 names={}
 return tuple(names.setdefault(root(j+r),len(names)) for j in range(len(J)))
def build(w):
 states=[(((0,0),),(0,))]
 id={states[0]:0}
 G=[]
 P=list(profiles(w))
 for I,T in states:
  row=Counter()
  for J,k in P:
   for s in range(-1-J[-1][1], I[-1][1]+1):
    U=extend(I,T,J,s)
    if U is not None:
     q=(J,U)
     if q not in id:
      id[q]=len(id);states.append(q)
     row[id[q]]+=1
  G.append(row)
 return G,[sum(b-a+1 for a,b in I) for I,_ in states]
if __name__=='__main__':
 import sys,time
 for x in sys.argv[1:]:
  w=int(x)
  t=time.time()
  G,a=build(w);n=len(G)
  print(w,n,sum(map(len,G)),time.time()-t,flush=True)
  L,R=2.,6.
  for step in range(12):
   m=(L+R)/2
   D=[m**-k for k in a]
   v=[1.]*n
   for u in range(26):
    y=[d*t for d,t in zip(D,v)]
    v=[sum(c*y[i] for i,c in p.items())for p in G]
   if v[0]>1:L=m
   else:R=m
  print(L,R,flush=True)

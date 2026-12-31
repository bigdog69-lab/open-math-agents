from transfer import build
def certify(w=9):
 # x=5/24. If A_ij is the number of allowed shifts,
 # the following iterates round each scaled column weight down.
 G,d=build(w)
 A=10**10
 v=[A]+[0]*(len(G)-1)
 print("width",w,"states",len(G),"transitions",sum(map(len,G)),"shifts",sum(sum(p.values())for p in G),flush=True)
 for n in range(1,181):
  y=[b*5**k//24**k for b,k in zip(v,d)]
  v=[sum(c*y[i] for i,c in row.items())for row in G]
  if n%20==0 or v[0]>=A:print(n,v[0],flush=True)
  if v[0]>=A:
   print('PASS',n,'columns',v[0],'at scale',A,'max',max(v),flush=True)
   return n,v[0]
 raise RuntimeError("no return certificate")
if __name__=='__main__':certify()

"""Replay the compact seven-cell proofs' integer data. See README for the Lean verification."""
from collections import defaultdict
from functools import cache
from pathlib import Path
import sys

def corners(h):
    a,b=h
    return [(a,b,1),(a-1,b,0),(a-1,b,1),(a-1,b-1,0),(a,b-1,1),(a,b-1,0)]
def neighbors(h):
    a,b=h
    return [(a+i,b+j) for i,j in ((1,0),(1,-1),(0,-1),(-1,0),(-1,1),(0,1))]
def norm(H):
    H=list(H)
    a,b=min(H)
    return tuple(sorted((x-a,y-b) for x,y in H))
def canonical(H):
    s=[]
    for _ in range(6):
        s.extend([norm(H),norm((b,a) for a,b in H)])
        H=[(-b,b+a) for a,b in H]
    return min(s)

def vs(H):
 return sorted(set(v for h in H for v in corners(h)))
def n4(H):
 return sum(len(set(neighbors(h))&set(H))==4 for h in H)
def near(H):
 return sorted(set(v for h in H for v in neighbors(h))-set(H))
def nextshapes(Hs):
 return sorted({canonical(h+(c,))for h in Hs for c in near(h)})
bases={4:[((0,0),(0,1),(1,0),(1,1))]}
for i in range(5,8):bases[i]=nextshapes(bases[i-1])
def group(h):
 n=len(vs(h))
 if n<=25:return 1
 if n==26:return 2 if n4(h)>=2 else 3
 return 4
def selected(i):return [(j,h)for j,h in enumerate(bases[7])if group(h)==i]

def rep(x):
 if isinstance(x,bool):return str(x).lower()
 if isinstance(x,int):return str(x) if x>=0 else '('+str(x)+')'
 if isinstance(x,tuple):return '('+','.join(map(rep,x))+')'
 if isinstance(x,(list,range)):return '['+','.join(map(rep,x))+']'
 if isinstance(x,str):return x
 raise ValueError(x)
def patch(h):
 return '{'+','.join(map(rep,h))+'}'
def decode(x,r,n=7):
 s=[]
 for _ in range(n):
  v=(x+r)%(2*r+1)-r
  s.append(v)
  x=(x-v)//(2*r+1)
 assert not x
 return s
def pay(tab,n):
 import numpy as np, scipy.sparse as sp
 from scipy.optimize import milp,LinearConstraint
 alloc=[]
 for i in range(n+1):
  row={a:t[i]for a,t in tab if a and t[i]}
  pos=[k for k in row if row[k]>0]
  neg=[k for k in row if row[k]<0]
  if not neg:alloc.append([]);continue
  cand=[]
  for c in neg:
   for a in pos:
    for b in [c-a,c+a]:
     if abs(b)>=a and abs(b) in pos:
      cand.append((c,(a if b==c-a else -a),b))
  # Integral flow on the signed Fourier modes. Exact validation below and in Lean.
  m=sp.lil_matrix((len(row),len(cand)))
  for j,(c,a,b) in enumerate(cand):
   m[neg.index(c),j]=-1
   for w in (a,b):m[len(neg)+pos.index(abs(w)),j]+=2
  v=np.array([row[k] for k in neg+pos])
  A=m.tocsr()
  cost=np.array([(1./min(-row[c],row[abs(a)]//2 or 1,row[abs(b)]//2 or 1))for c,a,b in cand])
  p=milp(cost,integrality=1,constraints=LinearConstraint(A,np.concatenate([v[:len(neg)],np.full(len(pos),-np.inf)]),v))
  assert p.success,(i,p.message)
  out=[]
  for (c,a,b),x in zip(cand,p.x):
   k=int(round(x))
   if not k:continue
   assert k>0
   t,u,w=[decode(z,n) for z in (c,a,b)]
   assert t==[j+l for j,l in zip(u,w)]
   out.append((t,u,w,k))
   row[c]+=k;row[abs(a)]-=2*k;row[abs(b)]-=2*k
  assert min(row.values())>=0
  alloc.append(out)
 return alloc
def graph(h):
 V=vs(h)
 graph=[set()for u in V]
 for c in h:
  r=[V.index(v)for v in corners(c)]
  for i,j in zip(r,r[1:]+r[:1]):
   graph[i].add(j);graph[j].add(i)
 return V,graph
def orient(h,side=None,order=None):
 V,g=graph(h)
 if side==None:side=int(2*sum(v[2] for v in V)<len(V))
 l=[i for i,v in enumerate(V)if v[2]!=side]
 r=[i for i,v in enumerate(V)if v[2]==side]
 if order is not None:r=[r[i]for i in order]
 return V,g,l,r
def mk(h,side=None,order=None):
 vs0,G,ll,rr=orient(h,side,order)
 n=len(rr);a=len(ll);N=len(G);M=2**n-1
 sites=[(x,y,bool(b))for x,y,b in vs0]
 root=min(range(N),key=lambda v:sum(abs(v-j)for j in range(N)))
 paths=[None]*N;paths[root]=[]
 todo=[root];tree=set()
 for i in todo:
  for j in sorted(G[i]):
   if paths[j] is not None:continue
   paths[j]=paths[i]+[(i,j)]
   tree.add(tuple(sorted((i,j))))
   todo.append(j)
 es=sorted((i,j)for i in range(N)for j in G[i]if j>i and (i,j)not in tree)
 assert len(es)==7
 def w(k,t):
  return sum((int((k,t)==e)-int((t,k)==e))*(2*n+1)**i for i,e in enumerate(es))
 lo=[[j for j,v in enumerate(rr)if v in G[u]]for u in ll]
 go=[[j for j,v in enumerate(rr)if G[u]&G[v]]for u in rr]
 vl=[[0]*n for _ in rr]
 code=[[0]*n for _ in rr]
 for i,u in enumerate(rr):
  for j in go[i]:
   if i!=j:
    v=rr[j]
    s,=G[u]&G[v]
    vl[i][j]=ll.index(s)
    code[i][j]=w(s,u)+w(v,s)
 deg=[len(G[u])for u in rr]
 rows=[((i,go[i]),sum(2**j for j in set().union(*go[i:]))) for i in range(n)]
 plan=[set() for _ in range(n+1)]
 B=2*28**n+1
 work=[0,0,0]
 @cache
 def rec(used):
  i=used.bit_count()
  req=M-used
  plan[i].add((used,req))
  if not req:return {0:1}
  if req&rows[i][1]!=req:return {}
  tab=defaultdict(int)
  for j in go[i]:
   if used>>j&1:continue
   mul=(-1 if (used>>j).bit_count()%2 else 1)*((1+B*deg[i]) if i==j else B)
   dx=code[i][j]
   for x,y in rec(used|1<<j).items():
    tab[dx+x]+=mul*y
    work[0]+=1;work[1]+=len(tab)
  work[2]+=len(tab)
  return tab
 res=defaultdict(int)
 for x,y in rec(0).items():res[abs(x)]+=y
 rec.cache_clear()
 tab=[(x,decode(y,B//2,n+1))for x,y in res.items()]
 assert tab[0][0]==0 and tab[0][1][1]==sum(deg)
 plan=[sorted(t)for t in plan]
 return {k:v for k,v in locals().items() if k in 'a n N M h sites ll rr lo go vl deg es paths code rows plan tab work'.split()}

# Order the smaller colour class to reduce the verified determinant tables.
# 
# At cut P of processed rows, each active state is a column image Q of a
# matching on P. Every column missed by Q must occur somewhere in the rows
# outside P. This criterion does not depend on the order used to reach P.
# Indeed, restricting a witnessing matching to any prefix still satisfies
# the criterion. A bitset indexed by Q permits exact DP over possible P.
# The chosen order is merely a proposal. All adjacencies are checked in Lean.

def optimum(h,side):
 V,G,ll,rr=orient(h,side)
 n=len(rr);full=(1<<n)-1
 opts=[tuple(j for j,v in enumerate(rr) if G[u]&G[v]) for u in rr]
 rows=[sum(1<<x for x in op)for op in opts]
 U=[0]*(full+1)
 for x in range(1,full+1):
  t=x&-x
  U[x]=U[x^t]|rows[t.bit_length()-1]
 universe=(1<<(full+1))-1
 zero=[universe//((1<<(1<<j))+1) for j in range(n)]
 yes=[universe^v for v in zero]
 mandatory={0:universe}
 def valid(t):
  if t in mandatory:return mandatory[t]
  b=t&-t
  r=valid(t^b)&yes[b.bit_length()-1]
  mandatory[t]=r
  return r
 states=[0]*(full+1);states[0]=1
 paths=[()]*(full+1)
 costs=[10**9]*(full+1);costs[0]=0
 for p in range(full):
  st=states[p]
  assert st
  avail=full-p
  shifts=[(st&zero[j])<<(1<<j)for j in range(n)]
  ns=[a.bit_count()for a in shifts]
  while avail:
   e=avail&-avail;avail-=e
   i=e.bit_length()-1
   seen=moves=0
   for j in opts[i]:
    seen |= shifts[j];moves+=ns[j]
   q=p|e
   cur=seen&valid(full-U[full-q])
   assert not states[q] or states[q]==cur
   states[q]=cur
   cost=costs[p]+2*seen.bit_count()+moves+cur.bit_count()
   if costs[q]>cost:paths[q]=paths[p]+(i,);costs[q]=cost
 return paths[full],costs[full]
def assess(h):
 candidates=[]
 for side in [0,1]:
  if len(orient(h,side)[3])*2>len(vs(h)):continue
  q,opt=optimum(h,side)
  for order in (q,q[::-1]):
   z=mk(h,side,order)
   count=sum(map(len,z['plan']))
   work=z['work']
   cost=13*count+work[0]+work[2]
   candidates.append((cost,side,order,count,work))
 return min(candidates)
def extract(line):
    import ast
    return ast.literal_eval(line.split(":=",1)[1].strip().removeprefix("!"))

def mkpayment(z):
    n=z["n"]
    def enc(v):return sum(x*(2*n+1)**j for j,x in enumerate(v))
    return [[(enc(a),enc(b),enc(c),m) for a,b,c,m in xs] for xs in pay(z["tab"],n)]

def verify(z,cs):
    n=z["n"]
    assert len(cs)==n+1
    for i,pays in enumerate(cs):
        vals={k:p[i] for k,p in z["tab"]}
        for c,a,b,m in pays:
            assert m>0
            assert decode(c,n)==[x+y for x,y in zip(decode(a,n),decode(b,n))]
            vals[abs(c)]+=m
            vals[abs(a)]-=2*m
            vals[abs(b)]-=2*m
        assert all(x>=0 for x in vals.values())

def audit(i,j,h,source):
    text=source.split("namespace SevenPatch"+str(j)+"\n")[1].split("end SevenPatch"+str(j)+"\n")[0]
    fields={line.split(":")[0][4:].strip():line for line in text.splitlines() if line.startswith("def ")}
    assert fields["H"].endswith(patch(h))
    if i==1:
        data=mk(h)
    else:
        cost,side,order,count,work=assess(h)
        data=mk(h,side,order)
    for key,field in (("lidx","ll"),("ridx","rr"),("go","go"),("es","es"),("preRows","rows"),("codeData","code"),("plan","plan")):
        assert extract(fields[key])==data[field],(i,j,key)
    radius=max(abs(x)for _,p in data["tab"]for x in p)
    n=data["n"]
    data["tab"].sort(reverse=True)
    packed=[(w,sum(x*(2*radius+1)**i for i,x in enumerate(p)))for w,p in data["tab"]]
    assert fields["expectedTable"].endswith("decodeEnc "+str(radius)+" "+str(n+1)+" "+rep(packed))
    cs=extract(fields["alloc"])
    verify(data,cs)
    if "--generate" in sys.argv:
        verify(data,mkpayment(data))
    print(i,j,data["N"],n,sum(map(len,data["plan"])),len(packed),sum(map(len,cs)))

if __name__=="__main__":
    if not __debug__:raise SystemExit("Run with assertions enabled.")
    root=Path(__file__).resolve().parent
    print("case patch sites GramSize states frequencies splits")
    for k in (1,2,3):
        src=next(root.glob("*.H"+str(k)+".lean")).read_text()
        for idx,shape in selected(k):
            audit(k,idx,shape,src)
    print("Verified all fourteen integer certificates.")

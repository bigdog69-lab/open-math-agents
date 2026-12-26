from itertools import permutations,product
from math import sqrt,atan2
def norm(u):
 d=sqrt(sum(x*x for x in u))
 return tuple(x/d for x in u)
def dot(u,v):return sum(x*y for x,y in zip(u,v))
d=(8,5,4)
e=norm((-5,8,0))
f=norm((-32,-20,89))
def pt(v):return (dot(e,v),dot(f,v))
def show(p):return '(%.4f,%.4f)'%pt(p)
normals=[(1,0,0),(0,1,0),(0,0,1)]+[s for s in product([1,-1],repeat=3) if dot(s,d)>0]
vertices=sorted({tuple(i*j for i,j in zip(p,s)) for p in permutations([2,1,0]) for s in product([1,-1],repeat=3)})
print(r'''\begin{center}
\begin{minipage}[c]{.42\textwidth}
\centering
\begin{tikzpicture}[scale=1.02,line join=round]''')
for n in normals:
 k=2 if sum(map(abs,n))==1 else 3
 pts=[p for p in vertices if dot(p,n)==k]
 c=[k*v/dot(n,n) for v in n]
 u,v=pt(c)
 pts.sort(key=lambda p:atan2(pt(p)[1]-v,pt(p)[0]-u))
 col='warm!'+str(int(dot(n,d)*3+8)) if k==2 else 'accent!'+str(12+int(dot(n,d)*1.9))
 print(r'\draw[draw=ink,line width=.62pt,fill='+col+'] '+' -- '.join(map(show,pts))+' -- cycle;')
for n in normals:
 k=2 if sum(map(abs,n))==1 else 3
 c=[k*v/dot(n,n) for v in n]
 print(r'\fill['+('warm' if k==2 else 'accent')+'] '+show(c)+' circle (1.65pt);')
print(r'''\end{tikzpicture}
\end{minipage}\hfill
\begin{minipage}[c]{.55\textwidth}\small
{\bfseries\color{ink}The Wulff shape $Z$}\\[5pt]
{\color{warm}\bfseries Six squares} have centres at the signed coordinate vectors scaled by two.\\[4pt]
{\color{accent}\bfseries Eight hexagons} have centres at the eight sign choices of $(1,1,1)$.\\[4pt]
The lines from the origin to these centres give the directions of the two families counted in Section~\ref{sec:increment}.
\end{minipage}
\end{center}''')

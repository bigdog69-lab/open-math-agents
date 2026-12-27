"""Generate the comb directly in lattice coordinates as TikZ source."""
from math import sqrt,cos,sin,pi

def poly(x,y):
    pts=[(x+cos(pi/6+j*pi/3),y+sin(pi/6+j*pi/3)) for j in range(6)]
    return ' -- '.join('({:.5f},{:.5f})'.format(*p) for p in pts)+' -- cycle'

print(r'\begin{tikzpicture}[scale=.289]')
for i in range(30):
    print(r'\draw[ink,line width=.52pt,fill=ink!4]',poly(sqrt(3)*i,0),';')
for i in range(15):
    x=sqrt(3)*(2*i+.5)
    print(r'\draw[ink,line width=.52pt,fill=green!12]',poly(x,1.5),';')
    print(r'\fill[gold] (%.5f,.5) circle (5.8pt);'%x)
print(r'\end{tikzpicture}')

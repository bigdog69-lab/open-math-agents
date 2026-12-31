"""Orthographic views of the exact m=3 coordinates and the face extension."""
from math import sqrt, sin, cos
from coordinates import regular,twin
from pathlib import Path

def ball_plot(points,reflected=False):
    data=[]
    for a,b,c in points:
        t=(a+b-c)/6
        x,y,z=[(j/3-9)/sqrt(2) for j in (a,b,c)]
        h=(-x-y+z)/sqrt(3)
        u=(x-y)/sqrt(2)
        v=(x+y+2*z)/sqrt(6)
        turn=0.29
        el=0.39
        r=cos(turn)*u+sin(turn)*v
        f=cos(turn)*v-sin(turn)*u
        H=cos(el)*h-sin(el)*f
        D=sin(el)*h+cos(el)*f
        color='shell' if t<4.5 else 'south'
        if reflected:
            if abs(t-4)<1e-5:color='gold'
            elif t>4:color='ocean'
        data.append((D,r,H,color))
    out=[r'\begin{tikzpicture}[scale=.56]']
    for d,x,y,c in sorted(data):
        out.append(r'\shade[ball color=%s,draw=ink!53,line width=.11pt](%.4f,%.4f) circle (.495);'%(c,x,y))
    return '\n'.join(out+[r'\end{tikzpicture}'])

def patch():
    def key(i,j):
        x,y=xy(i,j)
        return '(%.4f,%.4f)'%(x,y)
    # Vectors of the grid in the top patch have mutual angle 60 degrees.
    def xy(i,j):return (i+j*.5,j*sqrt(3)/2)
    out=[r'\begin{tikzpicture}[scale=.715,line cap=round]']
    for i in range(-1,7):
        for j in range(-1,7):
            x,y=xy(i,j)
            if x<-1.51 or x>5.51:continue
            out.append(r'\filldraw[draw=ink!25,fill=ice!78!white](%.4f,%.4f) circle (.225);'%(x+.5,y+.28867513))
    added=[(i,j) for i in range(5) for j in range(5) if i<4 and j<4 or i==4 and j<3]
    for i,j in added:
        for di,dj in [(1,0),(0,1),(-1,1)]:
            if (i+di,j+dj) in added:
                out.append(r'\draw[ink!58,line width=.8pt]'+key(i,j)+'--'+key(i+di,j+dj)+';')
    for i,j in added:
        color='gold' if i>=4 else 'ocean' if 1<=i<=2 and 1<=j<=2 else 'shell'
        out.append(r'\shade[ball color=%s,draw=ink!65,line width=.14pt]%s circle (.33);'%(color,key(i,j)))
    out.append(r'\end{tikzpicture}')
    return '\n'.join(out)
if __name__=='__main__':
    Path('regular.tex').write_text(ball_plot(regular(3)))
    Path('twin.tex').write_text(ball_plot(twin(3),True))
    Path('patch.tex').write_text(patch())

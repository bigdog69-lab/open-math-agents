"""Find a finite piece approaching a saddle in both directions. Search only."""
from pathlib import Path
import json
import numpy as np
from scipy.integrate import solve_ivp
def field(t,a):
    x,y,z=a
    return [.28-y*x+y*z, y*(x-1), z*(1-y)]

from math import exp,log
import sys

def aug(t,U):
    x,y,z=U[:3]
    a,b,c,d,e,f=U[3:]
    return (.28+y*(z-x), y*(x-1), z*(1-y),
            (c*(z-x)+y*(e-a)),(d*(z-x)+y*(f-b)),
            y*a+(x-1)*c, y*b+(x-1)*d,
            (1-y)*e-z*c,(1-y)*f-z*d)
def go(pt,tol=1e-12):
    # Start on the section, going down. Ignore the initial crossing.
    def ev(t,u):return u[1]-1 if t>.002 else min(u[1]-1,-1e-10)
    ev.direction=-1;ev.terminal=True
    x,w=pt
    z=exp(w)
    U=[x,1.,z,1.,0.,0.,0.,0.,z]
    q=solve_ivp(aug,(0.,20.),U,rtol=tol,atol=tol/250.,method='DOP853',events=[ev])
    assert q.status==1 and q.t[-1]>6
    x,y,z=q.y[:3,-1]
    a,b,c=q.y[3:,-1].reshape(3,2)
    X,Y,Z=field(0,[x,y,z])
    return np.array([x,log(z)]),np.array([a-b*X/Y,(c-b*Z/Y)/z]),q.t[-1]
def init(N):
    p=np.array([.1873,-5.268])
    for i in range(4):
        u,A,t=go(p,3.e-14)
        p-=np.linalg.solve(A-np.eye(2),u-p)
    eig,ev=np.linalg.eig(A)
    lam=eig[np.argmax(abs(eig))]
    g=A[0,1]/(lam-A[0,0])
    print('fixed',p,A,lam,g,flush=True)
    # Approximate preimages in (x, log z). First choose the other side
    # of the fold, then iterate the branch through the saddle.
    base=np.array([
        [0.1872967518144966, -5.267790968954285],
        [0.4375580863043353, -1.8358566435933645],
        [0.17605730667753144, -7.764781659387098],
        [0.22486779387579398, -3.757750106078628],
        [0.18039443514617529, -6.12983629200158],
        [0.19387433507807053, -4.812215421998516],
        [0.18473900645031302, -5.513758026567222],
        [0.1889075240045745, -5.137453557847969],
        [0.18651409327370982, -5.337421053634647],
        [0.18773630105380731, -5.230772115415605],
        [0.18707024441957185, -5.287520294270057]
    ])
    z=list(base[:N+1])
    while len(z)<=N:
        h=(z[-1][1]-p[1])/lam
        z.append(p+[g*h,h])
    z=np.array(z)
    # Multiple shooting. Each interior point maps to the previous one.
    # Match final log z to the saddle and put the far preimage on the
    # linearized unstable line. Neither condition is needed by the proof.
    for it,tol in enumerate([1.e-11,3.e-13,4.e-14,3.e-14]):
        B=np.zeros((2*N+2,2*N+2))
        rhs=np.empty(2*N+2)
        A=[];T=[]
        for j,s in enumerate(z):
            y,v,t=go(s,tol)
            A.append(v);T.append(t)
            if j==0:
                B[0,:2]=v[1]
                rhs[0]=y[1]-p[1]
            else:
                rhs[2*j-1:2*j+1]=y-z[j-1]
                B[2*j-1:2*j+1,2*j:2*j+2]=v
                B[2*j-1:2*j+1,2*j-2:2*j]=-np.eye(2)
        B[-1,-2:]=[1,-g]
        rhs[-1]=(z[-1,0]-p[0])-g*(z[-1,1]-p[1])
        dz=np.linalg.solve(B,rhs)
        z-=dz.reshape(-1,2)
        print(it,max(abs(rhs)),max(abs(dz)),flush=True)
    Z=np.vstack((p,z))
    H=np.array([go(p,3.e-14)[1]]+A)
    T=np.array([go(p,3.e-14)[2]]+T)
    slopes=np.full(len(Z),g)
    mult=np.full(len(Z),lam)
    for j in range(len(Z)-1,0,-1):
        r=H[j]@[slopes[j],1.]
        if j>1:slopes[j-1]=r[0]/r[1]
        mult[j]=r[1]
    return Z,H,T,slopes,mult


def gen(N):
 Z,_,T,S,_=init(N)
 r0=abs(Z[-1,1]-Z[0,1])
 scale=10**18
 boxes=[]
 # Widths in log z are tuned to cover the next target with room to spare.
 for j,((x,w),t,s) in enumerate(zip(Z,T,S)):
    z=exp(w)
    r=([.712,.49,.216,.423,1.05,.91,.67,.49,.37,.27,.205,.15,.116]+[.085]*80)[j]*r0
    m=s/z
    w0=z*r
    height=.015*r
    # x-shear, z halfwidth, x halfheight, nominal return time
    td=round(float(t),12)
    vals=[x,z,m*w0,w0,height,td]
    x,z,u,h,v,t=[round(float(a)*scale) for a in vals]
    boxes.append(dict(center=[x,z],exit=[u,h],entry=[v,0],time=t))
 W=len(boxes)
 mat=[[int(j in ([0,W-1]if i==0 else [i-1])) for j in range(W)] for i in range(W)]
 return dict(system='CS16',section=dict(y=1,direction=-1),denominator=scale,boxes=boxes,transition=mat)

if __name__=='__main__':
    if len(sys.argv)!=2:
        raise SystemExit("Usage: python3 discover.py NEWFILE.json")
    obj=gen(27)
    with Path(sys.argv[1]).open('x') as out:
        out.write(json.dumps(obj,indent=1).split(' "transition"')[0]+' "transition": [\n  '+',\n  '.join(json.dumps(v)for v in obj['transition'])+'\n ]\n}\n')

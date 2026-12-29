"""Recreate the two diagrams from answer.json and pair.json."""
import json
from math import sqrt
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib.patches import Polygon
from build import corners,sides

here = Path(__file__).parent
ink,teal,ochre,gray = "#152F48","#006C5B","#AA460B","#78909F"
matplotlib.rcParams.update({"pdf.fonttype":42,"font.family":"DejaVu Sans"})


def pos(v,turn):
    x,y = sqrt(3)*v[0]/2,v[1]/2
    return ((sqrt(3)*x-y)/2,(x+sqrt(3)*y)/2) if turn else (x,y)


def graph(ax,d,mode):
    H,A,S = (set(map(tuple,d[k])) for k in ("hexagons","alternating","selected"))
    long = mode == "chain"
    after = mode == "remaining"
    V = list(map(tuple,d["vertices"]))
    pts = {v:pos(v,long) for v in V}
    M,N = ({tuple(V[i] for i in e) for e in d[k]} for k in ("matching","secondMatching"))
    E = {e for f in H for e in sides(f)}
    labels = {(0,0):"A",(-1,-2):"B",(0,1):"U",(-1,0):"V",(1,-1):"W",
              (-2,-2):"L",(0,-3):"R"}
    if long:
        labels = {(-2,-2):"L₀",(-1,-2):"B₀",(0,-3):"R₀",(4,-5):"L₁",
                  (5,-5):"B₁",(6,-6):"R₁",(0,0):"A₀",(6,-3):"A₁"}
        for j,f in enumerate([(0,-4),(1,-5),(2,-5),(3,-6),(4,-6)]):
            labels[f]=str(j+1)
    for f in sorted(H):
        x,y = pos((2*f[0]+f[1],3*f[1]),long)
        tint = "#cbede3" if f in S else "#f9dcc3" if f in A else "white"
        if after:
            tint = "#ecf6f3" if f in S else "white"
        ax.add_patch(Polygon([pts[v] for v in corners(f)],fc=tint,ec="none",zorder=0))
        if not after:
            label = labels.get(f,"" if long else str(len(M&set(sides(f)))))
            color = (teal if f in S else ochre) if f in A else "#526d7d"
            ax.text(x,y,label,ha="center",va="center",color=color,
                    weight="bold" if f in A else "normal",fontsize=10 if f in A else 8.8)
    def lines(edges,color,width,level=1,ls="solid"):
        ax.add_collection(LineCollection([[pts[a],pts[b]] for a,b in sorted(edges)],
                          colors=color,linewidths=width,capstyle="round",linestyles=ls,zorder=level))
    lines(E,"#dbe4e7" if after else gray,.85)
    if after:
        lines(M-N,ink,2.8,3)
        lines(N-M,ochre,2.2,3,(0,(2.0,1.8)))
        pts1 = [pts[V[i]] for i in d["cycles"][0]]
        ax.scatter(*zip(*pts1),s=14,color=ink,lw=0,zorder=4)
        ax.text(0,0,"30",color=ink,ha="center",va="center",weight="bold",fontsize=14)
        x,y = [sum(t)/2 for t in zip(*(pts[V[i]] for i in d["cycles"][0][:2]))]
        ax.annotate("$e$",xy=(x,y),xytext=(x-1.3,y-.8),color=ink,fontsize=11,
                    arrowprops=dict(arrowstyle="->",color=ink,lw=.8,shrinkB=3))
    else:
        lines(M,ink,2.4 if not long else 1.9,2)
    ax.set_aspect("equal")
    x,y = zip(*pts.values())
    ax.set_xlim(min(x)-.15,max(x)+.15)
    ax.set_ylim(min(y)-.15,max(y)+.15)
    ax.axis("off")


def save(fig,name):
    fig.savefig(here/(name+".pdf"),metadata={"CreationDate":None,"ModDate":None})
    fig.savefig(here/(name+".png"),dpi=175)
    plt.close(fig)


if __name__ == "__main__":
    a = json.loads((here/"answer.json").read_text())
    fig,axes = plt.subplots(1,2,figsize=(7.12,3.51))
    fig.subplots_adjust(left=.01,right=.99,bottom=.015,top=.895,wspace=.065)
    for ax,t,mode in zip(axes,["A    One matching, seven alternating rings",
                               "B    Two choices after deleting five rings"],
                         ["original","remaining"]):
        graph(ax,a,mode)
        ax.set_title(t,fontsize=9.4,pad=8,color=ink,weight="bold")
    save(fig,"sextets")
    b = json.loads((here/"pair.json").read_text())
    fig,ax = plt.subplots(figsize=(7.12,4.12))
    fig.subplots_adjust(left=.006,right=.994,bottom=.006,top=.994)
    graph(ax,b,"chain")
    save(fig,"chain")

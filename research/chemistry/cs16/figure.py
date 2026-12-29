"""Optional illustration. The integration in this figure is illustrative only."""
from pathlib import Path
import json
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.patches import Polygon
from scipy.integrate import solve_ivp

root = Path(__file__).resolve().parent
doc = json.loads((root/"answer.json").read_text())
D = doc['denominator']
B = doc['boxes']
col = '#087261'
ink = '#193549'
branch = '#b74910'
mpl.rcParams.update({'pdf.fonttype':42, 'axes.spines.top': False,
    'axes.spines.right': False, 'axes.linewidth': .6, 'font.size':9})
fig,(a,b) = plt.subplots(1,2, figsize=(7.35,2.75), gridspec_kw={'width_ratios':[1.12,1]})
fig.subplots_adjust(left=.08,right=.979,bottom=.203,top=.838,wspace=.29)
for ax,title in ((a,'A    Successive downward crossings'),(b,'B    The two choices from box 0')):
    ax.set_title(title, loc='left', fontsize=9.3, color=ink, fontweight='bold', pad=9)
    ax.spines[['bottom','left']].set_color('#7592a1')
    ax.tick_params(length=3, labelsize=8, colors=ink)
    ax.set_axisbelow(True)
    ax.grid(color='#e1e7e8',linewidth=.5)


def velocity(t,v):
    x,y,z = v
    return (.28-y*x+y*z,y*(x-1),z*(1-y))


def section(t,v):
    return v[1]-1


section.direction = -1
run = solve_ivp(velocity, (0,5000), [3,1,5], method='DOP853',
                atol=1e-12, rtol=5e-11, events=section)
w = np.log(run.y_events[0][15:,2])
a.plot([-8.3,-1.21],[-8.3,-1.21],color='#8a9da5',dashes=(3,3),lw=.7)
a.scatter(w[:-1],w[1:],c=col,s=3,lw=0,alpha=.72)
a.set_xlim(-8.33,-1.28)
a.set_ylim(-8.33,-1.28)
a.set_xticks([-8,-6,-4,-2])
a.set_yticks([-8,-6,-4,-2])
a.set_xlabel('log z at a crossing',labelpad=2,color=ink)
a.set_ylabel('log z at the next crossing',labelpad=2,color=ink)
z = np.log([row['center'][1]/D for row in B])
for i,j in [(0,0),(2,1),(3,2),(4,3),(5,4),(6,5),(7,6)]:
    a.scatter([z[i]],[z[j]],s=32,color=branch,lw=.8,edgecolors='white',zorder=8)
for i,j,offset,label in [(0,0,(-13,-5),'0'),(2,1,(-13,4),'2'),(3,2,(6,-2),'3'),(4,3,(0,7),'4')]:
    a.annotate(label,(z[i],z[j]),xytext=offset,textcoords='offset points',
               fontsize=8.6,color=branch,weight='bold')
for i in (0,28):
    box = B[i]
    corners = np.array([np.array(box['center'])-B[0]['center']+
                    s*np.array(box['exit'])+t*np.array(box['entry'])
                    for s,t in [(-1,-1),(1,-1),(1,1),(-1,1)]])/1e9
    b.add_patch(Polygon(corners[:,::-1],lw=1.05,ec=col,fc='#d9efe9'))
b.set_xlim(-3.45,3.45)
b.set_ylim(-10,10)
b.set_xticks([-3,-2,-1,0,1,2,3])
b.set_yticks([-10,-5,0,5,10])
b.annotate('box 0',(-.54,1.17),color=ink,fontsize=8.6,ha='center')
b.annotate('box 28',(2.35,8.0),color=ink,fontsize=8.6,ha='center')
# A schematic horizontal crossing of the two boxes, along their common slope.
b.annotate('',xy=(-3, -3*2.2567),xytext=(3,3*2.2567),
           arrowprops=dict(arrowstyle='-|>',color=branch,lw=1.45,shrinkA=0,shrinkB=0))
b.set_xlabel('z offset  ×  10⁹',labelpad=2,color=ink)
b.set_ylabel('x offset  ×  10⁹',labelpad=2,color=ink)
fig.savefig(root/'returns.pdf',metadata={'CreationDate':None,'ModDate':None})
fig.savefig(root/'returns.png',dpi=180)

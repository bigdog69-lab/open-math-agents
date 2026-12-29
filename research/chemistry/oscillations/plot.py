"""Plot only the supplied integer polygons. Optional, outside the proof."""
from pathlib import Path
import json
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

root = Path(__file__).resolve().parent
obj = json.loads((root / 'answer.json').read_text())
mpl.rcParams.update({'font.size': 9.2, 'axes.spines.top': False,
                     'axes.spines.right': False, 'axes.linewidth': .6,
                     'pdf.fonttype': 42, 'pdf.compression': 9})
fig, axes = plt.subplots(1, 2, figsize=(7.2, 2.82))
fig.subplots_adjust(left=.077, right=.974, wspace=.225, bottom=.145, top=.84)
ink = '#193549'
for ax, band, ticks, lim, title in zip(
        axes, obj['annuli'],
        [[.9, 1., 1.1, 1.2], [1.25, 1.5, 1.75, 2., 2.25]],
        [[.84, 1.28, .85, 1.28], [1.08, 2.51, 1.70, 3.65]],
        ['A    Reverse time', 'B    Forward time']):
    c = band['center']
    ax.set_title(title, loc='left', color=ink, fontweight='bold', fontsize=10, pad=7)
    ax.spines[['left','bottom']].set_color('#7592a1')
    ax.set_axisbelow(True)
    ax.grid(color='#e1e7e8', linewidth=.5)
    for key, col, face in [('outer', '#087261', '#c8e9e2'), ('inner', '#ad480e', 'white')]:
        v = np.array(band[key]) / obj['denominator']
        ax.fill(*v.T, lw=1.25, edgecolor=col, facecolor=face)
    ax.plot(*c, marker='o', ms=4, mec='white', mew=.7, mfc=ink, zorder=10)
    ax.annotate(str(tuple(c)), xy=c, xytext=(-13, 30), textcoords='offset points',
                ha='right', fontsize=9.4, color=ink,
                arrowprops=dict(arrowstyle='-', linewidth=.7, color=ink, shrinkB=4))
    ax.axis(lim)
    ax.set_xticks(ticks)
    ax.set_yticks(ticks if c[0]==1 else [2., 2.5, 3., 3.5])
    ax.tick_params(length=2.6, colors=ink, labelsize=8.4)
    ax.text(1.012, -.019, '$x$', color=ink, transform=ax.transAxes)
    ax.text(-.094, 1.027, '$y$', color=ink, transform=ax.transAxes)
fig.savefig(root / 'annuli.pdf', metadata={'CreationDate': None, 'ModDate': None})
fig.savefig(root / 'annuli.png', dpi=180)

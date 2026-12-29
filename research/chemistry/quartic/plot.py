"""Illustration only. Run with NumPy and Matplotlib. Neither is used by the proof."""
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


s = np.poly1d([1., 0.])
Q = (s+21)*(s-6)*(s-7)**2
D = Q-(s+3)/4-1/64000
E = 1000*(s*s/4-s-3)**2+Q-s*s/16
_, d1, d2, d3 = sorted(D.r)
_, _, e1, e2 = sorted(E.r)


def arc(lo, hi, branch):
    w = np.linspace(0., np.pi, 360)
    S = lo+(hi-lo)*(1.-np.cos(w))/2
    delta = branch*np.sqrt(np.maximum(0., -D(S)/1000))
    delta[np.isclose(S, d1, rtol=0, atol=1e-10) | np.isclose(S, d2, rtol=0, atol=1e-10)
          | np.isclose(S, d3, rtol=0, atol=1e-10)] = 0
    P = S+3+1/8000+delta
    diff = np.sqrt(np.maximum(0., S*S-4*P))
    if lo in (e1, e2):
        diff[0] = 0.
    return np.stack([(S+diff)/2, (S-diff)/2])


half = np.hstack((arc(e1, d1, -1), arc(e2, d1, 1)[:, ::-1]))
middle = np.hstack((half, half[::-1, ::-1]))
outer = np.hstack((arc(d2, d3, -1), arc(d2, d3, 1)[:, ::-1]))
paths = [outer[::-1], middle, outer]
ink = "#193549"
teal = "#087261"
blue = "#125D99"
plt.rcParams.update({"font.size": 8, "text.color": ink, "axes.labelcolor": ink,
                     "xtick.color": ink, "ytick.color": ink, "pdf.fonttype": 42,
                     "font.family": "DejaVu Sans"})
fig, (ax, bx) = plt.subplots(1, 2, figsize=(6.45, 2.15), gridspec_kw={"width_ratios": [1, 2.15]})
fig.subplots_adjust(left=.07, right=.986, top=.875, bottom=.205, wspace=.37)
for m in (ax, bx):
    m.tick_params(axis="both", length=2, pad=2, width=.6)
    for name, spine in m.spines.items():
        if name in ("top", "right"):
            spine.set_visible(False)
        else:
            spine.set_color("#637D8B")
            spine.set_linewidth(.6)

ax.set(xlim=(1.47, 5.72), ylim=(1.47, 5.72), aspect="equal",
       xticks=[2, 3, 4, 5], yticks=[2, 3, 4, 5])
bx.set(xlim=(-3.7, 3.7), ylim=(-.066, .066), xticks=range(-3, 4),
       yticks=[-.05, 0, .05])
ax.set_title("Positive quadrant", fontsize=8.4, loc="left", pad=5, weight="bold")
bx.set_title("Using the conic equation as a coordinate", fontsize=8.4, loc="left", pad=5, weight="bold")
ax.set_xlabel("$y$", labelpad=1)
ax.set_ylabel("$z$", labelpad=5, rotation=0)
bx.set_xlabel("$y-z$", labelpad=1)
bx.set_ylabel("$yz-y-z-3$", labelpad=0)
Y = np.linspace(1.5, 5.7, 400)
ax.plot(Y, 1+4/(Y-1), lw=.8, ls=(0, (3, 2)), c="#8C9FAB")
bx.axhline(0., ls=(0, (3, 2)), lw=.8, c="#8C9FAB")
for i, (Y, Z) in enumerate(paths):
    color = blue if i == 1 else teal
    ax.fill(Y, Z, color=color, linewidth=1.05, zorder=4)
    bx.fill(Y-Z, Y*Z-Y-Z-3, fc=("#DCEAF6" if i == 1 else "#D4EEE9"), ec=color, linewidth=1.1)
for i, j in ((2,5), (3,3), (5,2)):
    ax.scatter([i], [j], s=10, color="#B04C12", zorder=5)
    bx.scatter([i-j], [0], s=11, color="#B04C12", zorder=5)
fig.savefig("ovals.pdf", metadata={"CreationDate": None, "ModDate": None})
fig.savefig("ovals.png", dpi=260)

# The cost of signaling completion · second version

[Left to Solve](https://lefttosolve.com/chemistry/p/counting-molecules-halting-versus-stable) · [15-page note](paper.pdf) · [LaTeX](paper.tex) · [Checks](checks.txt) · [First version](https://github.com/bigdog69-lab/open-math-agents/tree/bfa6228c9f83580d1472fe18200081143e4f6d0c/research/chemistry/counters)

**A logarithmic overhead, proposed for review.** A stable generator started from one leader can recover to a permanent output of $x$ from every reachable configuration. A halting generator must also be able to reach a persistent completion signal from every such configuration. With at most three inputs and three outputs per reaction, our bound on the number of halting rules is

$$O(r+d\log(d+1)),$$

where $r$ is the original number of rules and $d$ counts species in those rules together with the leader and output. As $d\le 6r+2$, this would imply

$$S(x)\le H(x)\le C S(x)\log(2+S(x)).$$

Here $S,H$ are minimum rule counts and $C$ is an absolute constant. The general **constant-factor comparison is open**. The claim is mathematical and needs independent review.

## Where the logarithm comes from

The first version cost $O(r+d^2)$. The new step on pp. 5–7 separates the number of control states from the cost of reaching them.

1. Keep a finite strongly connected projection closed under every projected move. If a specified uniform threshold on the remaining counters is unreachable, grow this finite projection. The new component-size bound uses the number of **new** coordinates and is independent of the starting counts.
2. In the projected graph, either a closed walk visits every edge with nonnegative total effect, or there is a bounded integer weight nonincreasing on cycles and strictly decreasing on a fixed tour. In the latter case, repeatedly cover the threshold and execute that tour. The weight forces eventual failure of coverability. The trip can be long even when the new component is small.
3. In the former case, once the threshold is reachable, use the tour repeatedly before invoking recovery. Two recoveries give a second tour preserving the exact coordinates of an inert output box. This shortens a successful path using one reverse covering bound and an integer sum with controlled prefixes.

With $k$ projection enlargements, the resulting path length $F$ has $\log_2\log_2 F=O(d+k\log(d+1))$. A fixed midpoint search and the explicit live halting compiler on pp. 12–14 give the claimed rule count. A linear bound for the double logarithm of the access and size parameters in Proposition 7 would suffice for the original comparison. The costly step is the threshold for a covering tour before **each** enlargement.

## Separate Lean files

[Reduction](Reduction.lean) · [Simulation](UnitProgram.lean) · [Original project paths](https://github.com/bigdog69-lab/open-math-agents/commit/23b7165bfcea073e8557a19461963e1cb243b2e6)

The formal result handles a different part of the question. A program with one control token and $19r+6$ unit counter instructions can stably generate the same output. A constant-factor comparison on those programs implies one for all networks. Both files passed the local project checker. The open hypothesis is R3.H1. The quantitative upper bound in the note has no Lean verification.

The first version of our simulation used R2 on the fork. Upstream R2 is the separate binary construction by @lee-pedri. These files use R3 and were checked again at the snapshot in [checks.txt](checks.txt). The model is from the statement by @nlhoahiep. The note credits the prior project ideas and the work of Luchsinger, Doty and Soloveichik, Leroux, and Künnemann et al.

## Reproduction

Run the following from this directory with Python 3.10 or newer and a LaTeX installation. The finite checks use only the Python standard library. The directed graph test covers all 6,561 assignments of two effects per edge from $\{-1,0,1\}$ on a fixed graph with two vertices, one loop per vertex and both connecting edges. The program also checks the arithmetic of the bounds, clipping, reverse guards, cycle ordering and small reversible reaction graphs. These are finite checks of proof steps.

```sh
sha256sum -c SHA256SUMS.txt
python3 checks.py
pdflatex -no-shell-escape -halt-on-error paper.tex
```

For the formal checks, use the upstream snapshot and paths in [checks.txt](checks.txt). Run the project checker first on R3 and then on R3.H2 with the reduction in place.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), 29 December 2026.

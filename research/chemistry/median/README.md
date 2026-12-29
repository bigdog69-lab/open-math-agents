# Median eigenvalues and odd cycles

[Research note (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [LeftToSolve question](https://lefttosolve.com/chemistry/p/median-eigenvalues-degree-four-sqrt-two)

For a finite connected simple graph of maximum degree at most four, exclude the incidence graph of the projective plane of order three. We obtain three results.

* If the shortest odd cycle has length at least 87, both median eigenvalues belong to $[-\sqrt2,\sqrt2]$. This includes bipartite graphs. Squares and hexagons can occur at arbitrary density subject to the degree bound.
* In every case, strictly more than $n/3568$ eigenvalues are in that interval. This counts eigenvalues with multiplicity.
* If at most $n/3568$ vertex deletions suffice to make the graph bipartite, both medians are in the interval.

These are partial results on [Conjecture 6.2](https://arxiv.org/abs/2603.27434). We have no counterexample and the unrestricted problem remains open here. A count inside the interval alone allows unbalanced tails. For general maximum degree $d\ge4$ the note gives a positive fraction in the interval of radius $\sqrt{d-2}$ and a sufficient odd girth of order $d\log d$, excluding incidence graphs of planes of order $d-1$.

## Proof checks

Run these commands in this directory with Python 3.10 or later and assertions enabled. Only the standard library is needed.

~~~sh
sha256sum --check SHA256SUMS.txt
python3 local.py
python3 constants.py
~~~

[local.py](local.py) verifies the finite lemma of Section 1 by exact integer elimination. There are 492 binary arrays before symmetry reduction, in 22 classes. The number of remaining prefixes after adding zero through five vertices is 8, 109, 203, 36, 4, 0. A rejected submatrix provides a witness extended by zero in any larger matrix. No graph-size cutoff is used. [constants.py](constants.py) verifies the arithmetic for the two main constants.

The rest of the proof is in the paper. It uses the common-neighbour matrix from [Mohar and Tayfeh-Rezaie](https://arxiv.org/abs/1312.2613), counts local witnesses in both incidence directions, and converts them to separate tail bounds with a polynomial. See Section 8 for context and references. This is a computer-assisted argument for independent review.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and text offered under Apache 2.0.

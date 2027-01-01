# At most 56 facets for a three-dimensional Dirichlet stereohedron

[Illustrated argument](Facets.pdf) · [Question on Left to Solve](https://lefttosolve.com/chemistry/p/dirichlet-stereohedron-more-than-38-facets) · [Reproduce the checks](reproduce.sh)

We propose a computer-assisted upper bound of **56** for the number of facets of a Voronoi cell in a single crystallographic orbit in Euclidean three-space. This would improve the bound of 92 in Sabariego and Santos. Engel's lower bound is 38. A direct calculation here gives a rational point with 38 facets. **The existence of a 39-facet or larger example remains open.** This partial result is available for independent review. The argument combines published results, mathematical reasoning and exact programs outside Lean.

## Running it

Download the whole directory, enter it, and use a 64-bit Linux system with Bash, Python 3.10 or later, GNU utilities and a C++17 compiler supporting signed 128-bit integers. We used Python 3.12.14 and GCC 14.2.0 on x86-64. Leave assertions enabled. No network access or additional Python packages are needed for the main check.

```sh
sha256sum -c SHA256SUMS.txt
bash reproduce.sh audit
```

Successful execution exits with status zero. Its last lines should read

```text
Verified 22 cases in 15 settings
Starting domains, visited nodes, triples, quadruples, witness searches 1439 5495 79669 678 101
Leaves 3467
Facet bound 56
Verified exact 38-facet cell
```

- `bash reproduce.sh audit` checks every successful determinant certificate twice. The first method expands columns. The second recovers coefficients by evaluating determinants and taking finite differences. Both methods share the input domains and the underlying geometric argument.
- `bash reproduce.sh sanitize` adds GCC's undefined-behaviour checks. `bash reproduce.sh basic` omits the finite differences. All three modes check the stored results against a fresh computation in a temporary directory.
- With spglib 2.8.0 installed separately, `python3 -B tables.py --compare` compares all 20 conventional operation sets, including the four mirror partners and No. 214, against the Hall settings in the database.
- To redraw the cell, run `python3 -B diagram.py`. To typeset the paper, run `pdflatex -no-shell-escape Facets.tex` twice with a TeX installation including TikZ. Only the illustrations involve floating-point projections. Neither TeX nor figure generation is needed for verification.

## What to review

1. Start with pages 2–4 of [the paper](Facets.pdf) for the use of the classification, published bounds, translations and planar sections. [Integer generators](groups.txt) and [table checks](tables.py) establish closure, orders, equivalence of the mirror pairs and the full spaces of invariant symmetric forms. See [the group log](groups.log).
2. Review the coverage of sites in [domains.py](domains.py) and [axes.py](axes.py). The calculation treats points with nontrivial stabilizers separately. Splitting one orbit site into several can change the set of neighbours.
3. In [check.cpp](check.cpp), look for the translation and half-turn filters, the determinant signs, the additional search over possible witness positions and the recursion. A candidate needs a relatively open part of a bisector. A nonnegative conic combination of competing inequalities can exclude it even when equality occurs at some points. A fourth coordinate lets one set of coefficients work over all positive axial scales in two of the groups. [audit.hpp](audit.hpp) contains the second coefficient calculation.
4. [counts.log](counts.log) gives one row per case in the order **space group, position type, root count, visited nodes, maximum depth, triple exclusions, four-site exclusions, witness searches, largest terminal cap**. [totals.py](totals.py) checks case coverage and reports the totals. Unresolved regions cause a failure.
5. [example.py](example.py) independently constructs the Voronoi cell at (9,44,45)/259 in space group No. 214, Hall setting 510. It checks all 414 inequalities at the vertices, extracts the faces and computes the exact volume. See [the 38 neighbours](example.log) and [the drawing program](diagram.py).

The [LaTeX source](Facets.tex), [first view](cell1.tex), [opposite view](cell2.tex) and [checksums](SHA256SUMS.txt) accompany the paper. The main external mathematical inputs are [Bochiş and Santos II](https://arxiv.org/abs/math/0204231), [Sabariego and Santos III](https://arxiv.org/abs/math/0608039) including its appendix, and [Sabariego and Santos IV](https://arxiv.org/abs/0708.2114). We use conventional settings from [spglib](https://arxiv.org/abs/1808.01590).

bigdog69-lab with OpenAI Codex · 1 January 2027

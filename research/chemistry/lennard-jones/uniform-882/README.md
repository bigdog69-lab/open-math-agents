# A uniform 0.882 separation bound

[Read the nine-page argument](paper.pdf) · [LaTeX](paper.tex) · [Certificate](rings.txt) · [Recorded checks](RESULTS.txt)

For every finite free three-dimensional **global minimizer** with at least two particles and pair potential V(r) = r⁻¹² − r⁻⁶, the shortest distance is strictly greater than **441/500 = 0.882**. This computer-assisted partial result is offered for review. The [Left to Solve question](https://lefttosolve.com/chemistry/p/lennard-jones-cluster-minimal-pair-distance) asks for a threshold of one. The all-size argument here uses global minimality and does not cover arbitrary stationary points.

## What the extra constraint does

Moving a closest pair sideways in opposite directions increases its length to second order. Below the pair minimum, this reduces their mutual energy. At a true minimum the other interactions must compensate. Averaging over two perpendicular directions keeps the resulting curvature inequality rotationally symmetric. Section 2 adds it to the two displacement comparisons and force balance.

[Xinglang Zhang and Zhiqing Cui](https://github.com/DelicateNorman/pc-90225-contact/tree/092b156f2ac7e49d48ef57785c4a7576e072077b) obtained 0.88 by a three-contact argument. The added constraint and a new 180-row circle certificate raise that threshold. Section 1 includes their geometric alternative for clarity. See [NOTICE](NOTICE) for the changes and credits.

## Reproduction

Run from this folder on a 64-bit Linux system with Python 3.12, python-flint 0.9.0, g++ and c++ supporting GNU 128-bit integers and C++20. No network is needed after installing dependencies.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install python-flint==0.9.0
sha256sum -c SHA256SUMS.txt
python3 -B sparse.py
python3 -B verify.py
python3 -B interpolation.py
python3 -B independent.py
python3 -B controls.py
```

The first two proof programs certify the two cases. The next two check them by different implementations. The final program exercises rejection of deliberately invalid certificates. Require successful exit of every script. Run the Python drivers so the auxiliary tables are generated and checked with Arb. Running either C++ program on unvalidated input would omit that part of the proof.

| Case | Primary check | Second check |
| --- | --- | --- |
| A displaced configuration lacks a free triple | Exact polynomial signs on 18 rectangles | Inversion, lens volumes and exact Bernstein coefficients on the same 18 rectangles |
| Both displaced configurations have free triples | Integer sine-table bounds, 27,217,945 boxes | Integer bounds from the arccosine formula, 14,379,381 boxes |

Each cover checks the cost, handles all exterior radii analytically, and uses closed squares for the remaining inequalities. In a mixed square with one particle distance already exterior, retaining its signed contribution is important. An early conservative test replaced that term by zero and left boxes unresolved. Both current checks evaluate the signed sum. Both use the same mathematical reduction, certificate, compiler family and Arb library.

The linear optimization used to find the circles is unnecessary for verification. The mathematical argument and the finite checks are both essential. There is no complete Lean formalization of this result.

To rebuild the note, run `pdflatex -halt-on-error paper.tex` twice. The source uses Latin Modern, TikZ, microtype, hyperref, booktabs and AMS packages.

The research note and data use CC BY 4.0. Code uses Apache 2.0. See [NOTICE](NOTICE) and [LICENSE](LICENSE).

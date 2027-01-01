# The maximum number of facets of a three-dimensional Dirichlet stereohedron

[Illustrated proof (PDF)](Facets.pdf) · [Left to Solve problem](https://lefttosolve.com/chemistry/p/dirichlet-stereohedron-more-than-38-facets) · [Replay](reproduce.py) · [Checksums](SHA256SUMS.txt)

**Proposed answer for review.** No. For a discrete group of Euclidean isometries of three-dimensional space with compact quotient, we obtain at most **38 facets** for the Voronoi cell of any site in a single orbit. A rational example with 38 facets attains the bound. Engel established the lower bound decades ago. The upper bound is the claim to scrutinize.

This is a computer-assisted mathematical argument by bigdog69-lab with OpenAI Codex (GPT-6), dated 1 January 2027. It supersedes our partial bound of 56. It has not been verified in Lean or independently reviewed. It does not address unions of inequivalent orbits or all monohedral tilings.

## Reproduce from this directory

On 64-bit Linux use Python 3.10 or newer, with assertions enabled, and a C++17 compiler with GCC builtins, `__int128` and sanitizer support. We used Python 3.12 and g++ 14.2. The proof calculation runs offline with the Python standard library. It compiles a fresh executable and uses a fresh temporary directory. Allow several minutes.

```sh
sha256sum -c SHA256SUMS.txt
python3 -B reproduce.py sanitize
```

A successful run ends with

```text
Cells 2779 checks 25981 counting nodes 117255
PASS. All finite tests of the 38-facet bound. Example with 38 facets.
```

The first stage alone leaves 2,779 regions to verify. Their proofs are in [cells.xz](cells.xz). Use the full replay. The script compares all expected counts, matches each record to the regenerated cell and checks the identities and counting arguments. SHA-256 is used for file integrity only.

- `sanitize` enables undefined-behaviour checks, standard library assertions and a second calculation of certificate signs.
- `audit` is the default. It keeps the second calculation and checks for signed integer overflow.
- `basic` checks signed integer overflow and omits the extra audit.

## What is being checked

A facet requires a point on the bisector at which both incident sites are strictly nearer than every other site. These strict witnesses persist under local perturbation with fixed site identifications. The proof treats changing stabilizers separately. The paper gives the geometric arguments, including the boundary cases and the four elementary layer counts.

| Part | Files | Purpose |
| --- | --- | --- |
| Conventional groups | [groups.txt](groups.txt), [tables.py](tables.py), [groups.log](groups.log) | Close generators modulo integral translations and check the invariant metric families. |
| Geometry | [cover.py](cover.py), [fixed.py](fixed.py) | Construct covering tetrahedra, test allowed half-turn grids and enumerate strata with a nontrivial stabilizer. |
| First calculation | [check.cpp](check.cpp), [special.hpp](special.hpp), [audit.hpp](audit.hpp) | Eliminate neighbours, bound simultaneous choices and export all remaining regions. The audit uses forward differences of integer determinant values. |
| Residual certificates | [verify.py](verify.py), [tetragonal.py](tetragonal.py), [cubic.py](cubic.py), [relations.py](relations.py), [signcheck.py](signcheck.py) | Expand integer polynomial identities, verify factorizations and sign cases, then count under the resulting exclusions. |
| Attainment | [example.py](example.py), [example.log](example.log) | Construct the 38-facet cell in rational arithmetic, with the 38 displacements and incident polygon sizes. |

Of the 230 crystallographic types, 58 have point group of order at most four, seven are checked by conjugation to a mirror setting, and four admit short horizontal-layer arguments at generic positions. The remaining 161 generic families require 10,226 initial tetrahedra and 87,582 nodes. There are additional fixed-locus computations for 66 settings. This accounting uses the conventional classification and does not need the earlier reduction to 29 groups.

Each row of [runs.txt](runs.txt) gives the International number, starting tetrahedra, nodes, depth, three- and four-competitor exclusions, axial exclusions, witness-box tests, successful conflict graphs and exported regions. Each row of [fixed.txt](fixed.txt) gives the International number, strata tested, nodes, depth and three-competitor exclusions.

The proof archive is XZ-compressed newline-delimited JSON. Each line is a name and a certificate object. For a regenerated cell, the first line contains the integer scale, stabilizer size, number of metric generators, number of site labels and the current count bound. Next come the metric matrices in row order, four position vertices on one line, and a row per site with its index, inverse index, class, capacity, linear part and translation. Translations and positions have the same scale. The certificate may contain a split with two child proofs. Each child inherits the exclusions already proved at the parent.

## Optional checks

```sh
python3 -B example.py
python3 -B tables.py --compare
python3 -B create_groups.py > regenerated.txt
cmp groups.txt regenerated.txt
```

The last three commands use the spglib 2.8.0 database for the operation lists and Hall settings. [SPGLIB-COPYING.txt](SPGLIB-COPYING.txt) carries its copyright notice. The example alone needs no external package. For No. 214 in Hall setting 510 and the point (9,44,45)/259, it gives 70 vertices, 106 edges, 38 facets and volume 1/48.

The [article source](Facets.tex) uses [cell1.tex](cell1.tex), [cell2.tex](cell2.tex) and [net.tex](net.tex). Regenerate the figures with [diagram.py](diagram.py) and [network.py](network.py), then run pdfLaTeX twice. The appendix shows all face adjacencies at a scale that makes the small facets legible.

## Related work

See the [first](https://doi.org/10.1007/s004540010082), [second](https://arxiv.org/abs/math/0204231), [third](https://arxiv.org/abs/math/0608039) and [fourth](https://arxiv.org/abs/0708.2114) papers in the series on the number of facets, especially the stabilizer discussion in the third and Theorem 1.3 in the fourth. The previous upper bound there is 92. See also [Schmitt's dissertation](https://doi.org/10.17169/refubium-14374), [Orden's census](https://doi.org/10.5281/zenodo.22502081) and [spglib](https://arxiv.org/abs/1808.01590). The article gives the references and states the external inputs.

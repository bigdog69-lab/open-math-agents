# Equal transmissions in capped fullerene nanotubes

[**Read the 13-page note**](Tubes.pdf) · [Left to Solve problem](https://lefttosolve.com/chemistry/p/transmission-irregular-fullerene) · [Arithmetic in Lean](Profiles.lean)

**Partial result for review.** Fix nonnegative tube indices p and q with width m = p + q at least five. A sufficiently long strip in a fullerene forces two distinct vertices to have exactly the same sum of shortest-path distances if either of the following conditions holds.

* The gcd of p and q is 1, 2, 3, 4 or 6.
* The width is at most 19.

The threshold is uniform over the caps. Section 2 defines the annulus in the dual and Section 12 gives a sufficient length. The theorem also applies when the pentagons are isolated. It excludes a family of potential witnesses. **The existence of a fullerene with all transmissions different remains open here.** The project asks for such an example or a general impossibility proof.

## Argument

For observers well inside the tube, a gate near each cap makes eventual distance differences exact. Their transmissions on each helical path have the form `m j² + b j + c`. Extending both ends preserves the differences of the constants. A short residue argument forces a collision for many index pairs, without knowing the constants. For the five exceptions through width 19, enumerate the permitted caps and calculate their effects separately. The comparison uses every length residue and twist, with no bound on the final tube length.

For example, the two marked vertices on page 1 belong to a 626-atom fullerene with caps of 12 and 24 atoms. Both have transmission 12,984. After extending to 658 atoms both have transmission 14,296.

## Reproduce

Use a Unix shell with Bash, Python 3.10 or later, and a C++17 compiler. No external graph library or precomputed molecular file is needed.

```sh
sha256sum -c SHA256SUMS.txt
bash run.sh
```

The script uses a temporary directory. It recompiles the comparison, regenerates each disc list from the two indices, compares the output byte for byte, then checks the examples. Allow several minutes for the width-18 run. Keep assertions enabled.

| Files | What is checked |
| --- | --- |
| [cylinder.py](cylinder.py) | Lattice coordinates, construction of the spherical dual, edge and link checks, distances |
| [discs.py](discs.py) and [ports.py](ports.py) | Exhaustive recursion after removing full layers, including possible chords, and conversion to bond lists |
| [collision.cpp](collision.cpp) | Exact cap responses, helices, all reduced pairs, and direct equality of the two integer expressions for each hit |
| [independent.py](independent.py) and [probe.py](probe.py) | The response formula on 8,808 positions in 292 explicit graph constructions, plus 392 sample graphs and the worked example |
| [Profiles.lean](Profiles.lean) | Integer identities and residue capacities for abstract quadratic profiles |

The optional sample generator in `cylinder.py` has a size parameter. Only `discs.py` is used for exhaustive cap generation. A sample outside the basic arithmetic test is not a counterexample.

| Indices | Marked fillings | Distinct responses | Cases tested directly | Log |
| --- | ---: | ---: | ---: | --- |
| 5, 5 | 151 | 113 | 25,520 | [check](check-5-5.txt) |
| 7, 7 | 2,745 | 2,254 | 20,322,064 | [check](check-7-7.txt) |
| 5, 10 | 5,324 | 4,751 | 135,427,950 | [check](check-5-10.txt) |
| 8, 8 | 8,341 | 7,093 | 99,570,048 | [check](check-8-8.txt) |
| 9, 9 | 21,985 | 18,928 | 1,432,577,988 | [check](check-9-9.txt) |

The last four counts in each log give hits at the first slope using opposite arguments, other hits at zero shift, hits at shift one in absolute value, and hits at larger shifts. All fourth entries are zero. The program exits unsuccessfully if a case is left unresolved.

## Verification boundary

The [seven Lean statements](Profiles.log) were compiled with Lean 4.33.1 and matching Mathlib. Given a matching Mathlib project, run `lake env lean -DautoImplicit=false /absolute/path/to/Profiles.lean`. The statements use only standard axioms. The graph geometry, normalization and completeness arguments are on paper. The programs check the finite part with integer arithmetic. The code and the note are open for scrutiny.

The PDF is built from [Tubes.tex](Tubes.tex) with pdfLaTeX. The problem is due to A. A. Dobrynin and A. Yu. Vesnin. See [their 2019 study](https://arxiv.org/abs/1905.01699) and [their 2021 study](https://arxiv.org/abs/2107.10105).

Contributed by @bigdog69-lab with OpenAI Codex, 31 December 2026.

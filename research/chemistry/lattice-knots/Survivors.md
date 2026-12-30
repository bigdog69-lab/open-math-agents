# Six-crossing lattice knots and the record table

Independent checks for [the 40-step question](https://lefttosolve.com/chemistry/p/minimal-lattice-length-six-crossing-knots) and the [record table](https://lefttosolve.com/chemistry/p/shorter-lattice-knot-up-to-eight-crossings) · 29 December 2026

## Findings

**Question 99 appears solved externally.** Chaitanya Chhabra and Srinjoy Som report a minimum of 40 steps for each of the three six-crossing knots. Their [18 November proof and run description](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/5a2387e9175a2a69abdb2b8e66b40d2c42beffa3/research/exact/PROOF.md#7-result-at-n--38-every-knot-with-at-least-6-crossings-has-len--40-c) is in the research tree of the same repository as the [paper on the knot 5₂](https://arxiv.org/abs/2612.27837). The latter paper stops at a different length. Credit for the length result belongs to the researchers.

I verified their archived output with two separate programs. I did not regenerate the full searches. The conclusion depends on the completeness of the authors’ normal forms and enumeration, and on the usual invariance of the knot determinant and identification of the small knots.

| Reference | Target determinant | Polynomial coefficients, low to high | Crossings in reference projection | Crossings in 40-step projection |
|:--|--:|:--|--:|--:|
| 6₁ | 9 | 2, −5, 2 | 7 | 7 |
| 6₂ | 11 | 1, −3, 3, −3, 1 | 6 | 7 |
| 6₃ | 13 | 1, −3, 5, −3, 1 | 6 | 7 |

For each row the normalized Alexander polynomial of the project reference matches the corresponding length-40 witness in the authors’ data. The check found regular diagrams with at most seven crossings. These polynomials distinguish the three knots among knots through seven crossings, as in the [project statement](https://github.com/lefttosolve2/open-math-agents/blob/191aa6e516a36a4af741194422deef36a7b7d3d3/statements/minimal-lattice-length-six-crossing-knots.lean). The number of vertices in a reference polygon is unrelated to its cubic lattice length because reference edges may have arbitrary lengths. The witness words use unit edges only.

### The lower bound

A shortest counterexample would have even length at most 38. Each step changes the parity of the sum of coordinates. Section 7 of the cited work reduces such a shortest polygon to at least one member of the enumerated lists up to lattice symmetry, reversal and the specified moves. The absolute determinant is unchanged under these operations, including mirror reflection.

| Source lists | Survivor words checked | Determinants seen | Occurrences of 9, 11 or 13 |
|:--|--:|:--|--:|
| [Earlier search](https://github.com/srinjoysom11/-K-NOT_THEORY/tree/718d6de22d97779e98a8d429cbcd529efc9d9aab/research/exact/out) from 20 through 38 | 27,947 | 1, 3, 5, 7 | 0 |
| [Later search](https://github.com/srinjoysom11/-K-NOT_THEORY/tree/b00272db88027e5193953a2726295a401835bec6/research/exact/out/lean42/local) from 4 through 38 | 253,280 | 1, 3, 5, 7 | 0 |

These are two searches with different filtering rules. Their counts should not be added to estimate distinct polygons. The earlier list gives the same determinant counts in two rational projections in Python and a third projection in C++. The latter program also checked all the words of the second search. In particular the second check uses the shorter lengths too. This obstruction needs no full classification of the returned knots.

**Calculation.** For a regular projection, label the arcs from one undercrossing to the next. At each crossing give the overpassing arc coefficient 2 and the incoming and outgoing arcs coefficient −1 each, adding coefficients when arcs coincide. The absolute determinant of a matrix obtained by deleting one row and one column is the knot determinant. Equivalently this evaluates the Alexander matrix at −1. We use fraction-free elimination. All crossing and order tests are integer or rational. The C++ implementation uses direction (101, 103, 107). Its pairwise coprime components exceed the lengths of the walks, so distinct parallel lines of lattice edges cannot project to the same line within the coordinate range. The program checks for endpoint incidences and coincident events. The Python code additionally computes the Alexander polynomial on the reference curves and witnesses, using the signed crossing relations and exact polynomial division.

## Question 126 has an external partial result

The later [theorem](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/b00272db88027e5193953a2726295a401835bec6/research/exact/lean42/L42/Final.lean) is conditional on the knot-class and colouring hypotheses and the computations. The [research notes](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/b00272db88027e5193953a2726295a401835bec6/research/exact/lean42/RESUME.md) identify the mathematical dependencies. The reported lower bounds match the record for 8₁₉ at 42 steps and for 7₁, 7₃, 7₄, 7₇ and 8₂₀ at 44 steps. They also give 44 for 7₂, 7₅ and 7₆, whose listed lengths are 46. This rules out an improvement for six entries if the proof and computations hold. It leaves other entries open.

I checked all 21,824 distributed logs for lengths 34, 36, 38, 40 and 42, matching all 186,816 target records, part numbers, totals and zero exit statuses against the expected coverage and summaries. I also checked all 1,377 local logs and word lists from 4 through 38. All 1,344 overlapping lists at 34, 36 and 38 match the output digests in the distributed logs. The 40- and 42-step audit covers log consistency only. I did not rerun those enumerations or verify every colouring. Neither result is a completed proof in the Left to Solve Lean project.

## Reproduction and attribution

Use the companion archive on a system with Python 3.10+, python-flint and a C++17 compiler supporting 128-bit integers. Leave assertions enabled. Run `bash check.sh` from its directory. The Python check of all earlier words twice may take several minutes. The script writes the temporary word list and executable in a scratch directory. See `results/` for the observed outputs.

The underlying search results are by Chhabra and Som, [licensed under CC BY 4.0](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/718d6de22d97779e98a8d429cbcd529efc9d9aab/LICENSE). The archive contains selected unmodified word lists and log files repacked from the two pinned sources above. The reference coordinates in `targets.json` are transcribed from @nlhoahiep’s statement linked above. All conclusions are offered for independent review. This check and its original code were prepared for @bigdog69-lab with OpenAI Codex (GPT-6).

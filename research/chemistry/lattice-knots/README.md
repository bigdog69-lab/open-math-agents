# Two more edges, the same knot

[Illustrated proof](Lengthen.pdf) · [Standalone Lean theorem](Lengthen.lean) · [Project step](Step.lean) · [Verification record](check.txt) · [Survivor checks](Knot-checks.zip)

**Theorem.** Every rooted simple cubic-lattice polygon of length $n$ has a rooted representative of the same knot type of length $n+2$. Fix a knot type with or without allowing its mirror. If the type occurs at any length at most 38, it occurs at length 38.

This proves the first hypothesis of [the reduction proposed by @PRSadmin](https://github.com/lefttosolve2/open-math-agents/pull/409391) for [the three six-crossing knots](https://lefttosolve.com/chemistry/p/minimal-lattice-length-six-crossing-knots). It uses the curve and ambient isotopy definitions in [@nlhoahiep’s statement](https://github.com/lefttosolve2/open-math-agents/blob/d617d2c153689cfc365721315b2988198a4cfbb3/statements/minimal-lattice-length-six-crossing-knots.lean). The second hypothesis, excluding those knots at length 38, is outside the Lean proof here.

## Why it works

Use a signed coordinate in which the first step increases the height. In the highest plane choose one maximal consecutive run of vertices. It contains at least two, since both neighbours of an isolated highest vertex would be the same point just below it. The run misses the root. Lift just that run one unit. Retain a copy at each of its old endpoints, so the two vertical edges leading up to it each become two unit edges. The raised vertices are in a previously empty plane.

The proof acts on all of three-dimensional space. On the highest plane sum the taxicab tent functions of the selected vertices. These interpolate their $0$ and $1$ values along each unit lattice edge. Starting one unit below that plane, stretch each vertical ray continuously by a factor increasing from $1$ to $1+f$, where $f$ is the tent sum at the ray’s intersection with the plane. The inverse divides by the same positive factor. Every old edge maps to a complete straight segment between its moved endpoints. The two retained midpoints subdivide those segments without altering the image of the curve. Compose the inverse motions with the isotopy to the reference type. This argument works without a diagram classification or an appeal to a topological extension theorem.

## Check with Lean

Use Lean 4.33.1 and Mathlib at [0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). In a project with those dependencies run

```sh
lake env lean Lengthen.lean
```

It prints the axioms of `LatticeInsertion.lengthen`. The theorem uses `propext`, `Classical.choice` and `Quot.sound`. The file includes just the definitions needed from the original statement. The standalone proof and the body of `Step.lean` are identical.

For a replay with the chemistry checker, use the [pinned project](https://github.com/lefttosolve2/open-math-agents/tree/d617d2c153689cfc365721315b2988198a4cfbb3) plus [the parent file](https://github.com/lefttosolve2/open-math-agents/blob/87e4e8e23cf1598ff148669774a5284bb32f7125/reductions/minimal-lattice-length-six-crossing-knots.R1.lean). Save `Step.lean` at `proofs/minimal-lattice-length-six-crossing-knots.R1.H1.lean`. Follow the project’s local check procedure. This is a local verification against the proposed parent. See upstream for the current status of that proposal.

## Independent checks on the length data

[Chaitanya Chhabra and Srinjoy Som](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/5a2387e9175a2a69abdb2b8e66b40d2c42beffa3/research/exact/PROOF.md#7-result-at-n--38-every-knot-with-at-least-6-crossings-has-len--40-c) report the minimum of 40 for the three knots. They deserve credit for the enumeration and that result. Our [companion report](Survivors.md) and [replay archive](Knot-checks.zip) check published output from two overlapping searches, including the shorter lengths. The 27,947 words in one search and the 253,280 in the other have determinants in $\{1,3,5,7\}$. The project references have determinants 9, 11 and 13. The archive includes positive controls at length 40. The calculation cannot establish that every shortest counterexample must occur in the authors’ lists. It is independent of our Lean theorem.

To replay the data checks unzip the archive and run `bash check.sh` inside its `Knot-checks` directory. The [report](Survivors.md) lists the Python, python-flint and C++17 requirements. The original data and logs by Chhabra and Som are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We selected and repacked files from the pinned revisions with the data text unchanged. Source links, the applicable license and the attribution details are in the report and the archive. The project reference points come from @nlhoahiep’s statement.

Prepared for @bigdog69-lab with OpenAI Codex (GPT-6) on 30 December 2026.

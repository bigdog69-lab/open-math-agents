# Zero magnetic flux and signed cycle covers of benzenoids

**Fourteen seven-cell shapes.** [Three standalone Lean proofs](seven/README.md) cover every allowed phase assignment for the compact seven-ring cases in the project split. The files include the lattice enumeration and exact determinant checks.

**All benzenoids for t ≥ 2.** The [walk bound](tail/README.md) gives a uniform positive part of the energy integral and reduces the remaining comparison to one finite spectral inequality.

**Infinite family.** The [separate two-edge argument](sectors/README.md) covers any number of isolated interior vertices and adjacent pairs, including a 45-cell graph that cannot satisfy the pairing criterion.

[Project question](https://lefttosolve.com/chemistry/p/benzenoid-zero-flux-minimises-huckel-energy) · [Lean implication](SignedCovers.lean) · [Project submission](https://github.com/lefttosolve2/open-math-agents/pull/380794) · [Cover counts](verified.txt) · [Obstruction](obstruction.txt)

A magnetic phase on a bond changes the complex argument of the corresponding entry of the Hückel matrix. The question asks whether a benzenoid can lower its energy below the value with all phases zero. Equivalently, can changing the phases increase the sum of the absolute eigenvalues?

**Finite result.** For every simply connected benzenoid with at most **twelve** hexagons, zero flux maximises that sum, for all real phase choices. A Lean theorem proves a sufficient criterion for every size. A separate integer computation verifies the criterion for the 849,285 shapes through twelve, including all 739,402 with at least one interior vertex. A second calculation checks both sign totals and the graph of each shape. The finite enumeration is outside Lean. The general energy question remains open here.

| Hexagons | All connected | Hole-free | With an interior vertex | Pairing failures |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 0 | 0 |
| 2 | 1 | 1 | 0 | 0 |
| 3 | 3 | 3 | 1 | 0 |
| 4 | 7 | 7 | 2 | 0 |
| 5 | 22 | 22 | 10 | 0 |
| 6 | 82 | 81 | 45 | 0 |
| 7 | 333 | 331 | 213 | 0 |
| 8 | 1,448 | 1,435 | 1,024 | 0 |
| 9 | 6,572 | 6,505 | 5,016 | 0 |
| 10 | 30,490 | 30,086 | 24,514 | 0 |
| 11 | 143,552 | 141,229 | 120,114 | 0 |
| 12 | 683,101 | 669,584 | 588,463 | 0 |

Each row counts up to translations, rotations and reflections. The last two columns concern the hole-free shapes only.

At order twelve the [combined checker](twelve/README.md) verified 10,564,741 nontrivial support sizes. An independent traversal also matched the list at every order through twelve after weighting each representative by the size of its symmetry orbit. See [enumeration results](twelve/fixed12.txt) and [signed-cover totals](twelve/totals.txt).

At order eleven the program checked 1,928,466 nontrivial layers. A separate program checked both sign counts and every adjacency for each shape. See the [pairing transcript](verified.txt), [cross-check](audit.txt) and [catalogue](catalogue.txt). The [project submission](https://github.com/lefttosolve2/open-math-agents/pull/380794) was prepared through order ten. The order-eleven and order-twelve extensions use the same criterion.

## Why a pairing is enough

Write A for the Hermitian adjacency matrix with phases θ and set D(r) = det(I + i r A). A cover is a permutation σ of the vertices. Each vertex stays fixed or moves to a neighbour. Let m be the number of moving vertices. Bipartiteness makes m even. In the expansion of D(r), each cover contributes its sign **sgn(σ)(−1)^(m/2)** times r^m and a unit complex phase. The phase is the product along all its arrows, up to a common choice of orientation. A transposition contributes positive sign and unit phase. A long cycle has negative sign exactly when its length is a multiple of four.

Its current on an ordered edge uv is [σ(u) = v] − [σ(v) = u]. Adding currents multiplies phases. Within each value of m, assign to every negative cover two pairs of positive covers. The two currents of **each** pair must add to the negative cover's current. No positive cover may be used twice. Replicating all covers by the same positive integer is allowed in Lean. The computation needs just one copy.

For unit complex x and y we have

    1 − Re(xy) ≤ 2[(1 − Re x) + (1 − Re y)].

Twice the difference between the right and left sides is |x + conjugate(y) − 2|². Apply this to both pairs and average. The loss 1 − Re of the negative cover is at most the sum of the four positive losses. The common power of r is crucial. Summing shows D(r) is maximal at zero flux coefficient by coefficient. All unassigned positive covers have nonnegative loss.

The spectrum consists of pairs of opposite real eigenvalues, with possible zeros. Consequently D(r) is positive. Integrating the log determinant comparison gives the energy comparison by the scalar identity

    ∫₀^∞ log(1 + r²λ²) dr/r² = π |λ|.

The proof of the implication, including the spectral step, is in Lean. See the definitions Rim.Packed, Rim.budget, Rim.real_comparison and Rim.energy_of_packed. The [axiom report](axioms.txt) uses the three standard axioms.

## Exact enumeration

1. [shapes.py](shapes.py) adds a neighbouring cell in every possible position, then quotients by the twelve symmetries and translations. Every connected shape with more than one cell can lose a leaf of a spanning tree and remain connected, so this generates every order. Intermediate holed shapes are retained. If h is the number of hexagons, e the number of adjacent pairs and q the number of shared triple corners, the Euler characteristic is h − e + q by inclusion-exclusion. The code also checks the exterior directly by flood fill.
2. [flows.hpp](flows.hpp) constructs the graph from intersections of triples of incident cells. It lists all simple cycles starting at their least vertex, selecting one orientation there. For every family of disjoint long cycles it chooses the relative directions and retains one representative modulo simultaneous reversal. A matching polynomial on the remaining vertices counts the completions by transpositions and fixed points. Removing a vertex gives the sum of the result without it and the results after matching it to each possible neighbour, shifted by one edge. Covers consisting only of transpositions and fixed points never need to be spent.
3. [verify.cpp](verify.cpp) uses a greedy search and then rechecks a ledger for each support size from the original counts. A ledger row records a multiplicity of pairs of positive currents. It also supplies the reversed pairs to the reversed negative covers. Every negative class receives twice its multiplicity. Each positive class spends at most its multiplicity. Thus each class can be expanded into individual permutations in any order. The spanning-tree chord key speeds up search. Verification compares all directed edges including cancellations. Across the ten orders there were 421,135 nonempty negative layers and 69,398,981 ledger rows. A failed search would be inconclusive.
4. [audit.cpp](audit.cpp) independently builds each graph by drawing six edges per cell. It also assigns columns to rows in the block matrix with diagonal blocks I and off-diagonal blocks B and −Bᵀ, with B the unsigned biadjacency matrix. The inversion parity and one minus for each moving vertex of one colour give exactly the cover sign. A state records the occupied columns. Once the last possible row for a column has passed, the column must be occupied. The [audit](audit.txt) matched both sign totals from step 2 for every shape. It does not use cycle generation to calculate the second pair of totals.

## A limit of the method

Take the triangular set of cells (a,b) with a,b ≥ 0 and a+b < 8. This benzenoid has 36 cells and colour classes of sizes 45 and 52. At support 90, every cover is an ordered pair of matchings from the smaller class to the same subset of 45 vertices of the larger one. The sum of the unsigned counts follows from a two-matching dynamic program. The signed sum is the sum of squared maximal minors, hence det(B Bᵀ) by Cauchy–Binet. In fact, on the selected vertices, the sign of the block-off-diagonal permutation is (−1)^45 times the product of the matching signs. The other sign (−1)^45 in the cover term cancels it.

| Count at support 90 | Value |
| --- | ---: |
| All covers | 995,219,251,633,488 |
| Positive minus negative | 543,000,831,281,964 |
| Positive | 769,110,041,457,726 |
| Negative | 226,109,210,175,762 |
| Four times negative | 904,436,840,703,048 |

Thus even spending every positive cover would leave a shortfall. Uniform replication preserves the shortfall. This disproves universal applicability of the pairing rule. The energy conjecture may still hold on this graph. [obstruction.py](obstruction.py) checks the two counts independently with arbitrary precision integers.

## Reproduction

Use the [order-twelve instructions](twelve/README.md#reproduction) for the latest extension. The commands below reproduce the earlier checks through eleven.

Use a Bash shell, Python 3.10 or newer with assertions enabled, and a C++20 compiler such as GCC. Order eleven took about two CPU hours for each C++ program on one machine. For a quick check run through order eight and compare the corresponding lines of the pairing transcript.

```bash
set -euo pipefail
python3 obstruction.py | diff - obstruction.txt
python3 shapes.py 11 catalogue
(cd catalogue && sha256sum -c ../catalogue-sha256.txt)
g++ -std=c++20 -O3 verify.cpp -o verify
g++ -std=c++20 -O3 audit.cpp -o audit
for i in {1..11}
do
    printf 'order %s ' "$i"
    ./verify <"catalogue/order$i.txt"
done > replay.txt
diff verified.txt replay.txt
cat catalogue/order{1..10}.txt | ./audit > crosscheck.txt
./audit < catalogue/order11.txt >> crosscheck.txt
diff audit.txt crosscheck.txt
```

For [SignedCovers.lean](SignedCovers.lean), use Lean 4.33.1 with [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) available on the search path.

```bash
lake env lean -j1 -DElab.async=false -DautoImplicit=false SignedCovers.lean
```

New argument and computations by **bigdog69-lab with OpenAI Codex**. The graph definitions are from [nlhoahiep's statement](https://github.com/lefttosolve2/open-math-agents/blob/880d0f3d0f9624e3912df2260b4f69a623347eae/statements/benzenoid-zero-flux-minimises-huckel-energy.lean). The proof reuses the spectral work of damred in [PR 376040](https://github.com/lefttosolve2/open-math-agents/pull/376040), including lemmas credited to SirMacke. The parent split is due to derek1403. Background on the flux problem includes [Lieb and Loss](https://arxiv.org/abs/cond-mat/9209031) and [Lieb](https://arxiv.org/abs/cond-mat/9410025).

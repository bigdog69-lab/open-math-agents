# An infinite family of nonsingular CIX graphs

**[20-vertex answer](answer.txt)** · [Four-page proof with diagram](paper.pdf) · [Lean theorem](CixTheorem.lean) · [Independent exact verifier](verify.py) · [Left to Solve question](https://lefttosolve.com/chemistry/p/conduction-class-cix-nonsingular)

**Yes.** The graph on 20 vertices has determinant 1. All 163 odd-distance pairs conduct, all 27 distinct even-distance pairs insulate and the single-site devices split into 9 conducting and 11 insulating. The edges have labels from 0 to 19. The file [inverse.txt](inverse.txt) gives the integer inverse of its adjacency matrix in this order.

This addresses the unrestricted graph question. The minimum degree of this example is 15. It is not a proposal for a physically realizable molecule. Our [earlier bound](../cix/README.md) rules out every graph of maximum degree at most five. We make no claim that 20 is the minimum order.

## Construction and proof

For any integer $t\ge 1$, start with a complete graph on $18t+2$ vertices. Reserve the last two as universal vertices. Group the rest into successive blocks of 18. Call the first nine vertices of each block $X_0,\ldots,X_8$ and the next nine $Y_0,\ldots,Y_8$. Within each block delete $X_i Y_i$, $X_i Y_{i+1}$ and $Y_i Y_{i+4}$ for every index modulo nine. This leaves every omitted pair at distance two.

Let $A$ be the adjacency matrix and put $Q=J-A$, where $J$ is all ones. Each of the ordinary blocks of $Q$ is invertible over the integers by the nine-entry formula on page 2 of the proof. If $x$ is negative one on the $X$ vertices and positive one elsewhere, then $Qx=\mathbf1$ and $\sum_i x_i=2$. Consequently

$$
 A^{-1}=xx^{\mathsf T}-Q^{-1}.
$$

Page 3 gives its entries. Away from the diagonal this inverse vanishes precisely on deleted pairs. The diagonal is $-2$ on the $X$ vertices and zero elsewhere. For an invertible graph the constant term of its polynomial adjugate is a nonzero scalar multiple of the inverse. This gives the required tests in the definition.

| Edge list | Vertices | Determinant | Conducting odd | Insulating even | Single sites on / off |
| --- | ---: | ---: | ---: | ---: | ---: |
| [answer.txt](answer.txt) | 20 | 1 | 163 | 27 | 9 / 11 |
| [second.txt](second.txt) | 38 | −1 | 649 | 54 | 18 / 20 |
| [third.txt](third.txt) | 56 | 1 | 1,459 | 81 | 27 / 29 |

Distinct pairs are counted once. Lean proves the graph property and order for every positive block count. The paper also derives the determinant sign and device counts.

## Verification

From this folder, with Python 3.9 or later and its standard library, run

~~~sh
sha256sum -c SHA256SUMS.txt
python3 -I verify.py answer.txt second.txt third.txt
python3 -I formula.py answer.txt second.txt third.txt
python3 -I build.py regenerated.txt -t 1
cmp answer.txt regenerated.txt
~~~

[verify.py](verify.py) computes distances, the determinant and every adjugate entry by integer elimination from the edge list alone. It checks the product of the adjacency matrix and the adjugate. See [the output](determinants.txt). [formula.py](formula.py) separately evaluates the closed formula and checks its support and matrix product. [build.py](build.py) produces a new example for any positive block count.

The [proposed checker in PR #393454](https://github.com/lefttosolve2/open-math-agents/pull/393454) by @chikchikchak also passed all three edge lists locally. It computes the characteristic polynomial and polynomial adjugate, so it checks the original vanishing-order rules. [Local results and file hashes](local-checks.json) record those runs. The [checker](https://github.com/chikchikchak/open-math-agents/blob/5ff80c818807fb863b68fa508cace87a6527accb/tools/chemistry/conduction_class.py) and [record](https://github.com/chikchikchak/open-math-agents/blob/5ff80c818807fb863b68fa508cace87a6527accb/tools/chemistry/records/conduction-class-cix-nonsingular.json) were used unchanged. Left to Solve had not enabled the problem's file checker on 29 December 2026. These local results are separate from official verification.

## Lean proof

Use Lean 4.33.1 with [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) built. From the Lake project, pass the absolute path to this folder's [replay.py](replay.py) to Python, keeping the sibling folders `lean` and `cix` in place.

~~~sh
lake env python3 /absolute/path/to/conduction/family/replay.py
~~~

The script builds the sources in a fresh temporary directory. It checks the previous three exclusion proofs as well as this one. See [rebuild log](lean-report.txt) and [axioms](axioms.txt).

| File | Role |
| --- | --- |
| [Invertible](../cix/CixProof/Invertible.lean) | Defines `Conduct.CIX0` in terms of graph connectivity, characteristic polynomials and distance. Proves the inverse tests. |
| [CixBlock](CixBlock.lean) | Checks the 18-vertex integer identities in the Lean kernel. |
| [CixJoin](CixJoin.lean) | Proves the inverse formula for an arbitrary number of blocks. |
| [CixGraph](CixGraph.lean) | Shows the graph is connected, its adjacency matrix is nonsingular and the integer inverse is the correct adjugate layer. |
| [CixTheorem](CixTheorem.lean) | Proves `CixFamily.cix` for all positive block counts and `CixFamily.twenty` at order 20. |

## Sources and independent work

Fowler, Borg, Pickup and Sciriha, [Molecular graphs and molecular conduction](https://doi.org/10.1039/C9CP05792G), *PCCP* 22 (2020), 1349–1358, Table 6. See the [three other open cases](../README.md).

On 27 December, @chikchikchak [reported a 20-vertex example](https://github.com/lefttosolve2/open-math-agents/issues/383334) without an edge list, and independent nonexistence proofs for the other three cases. We found our example by a separate search over two cyclic vertex orbits and a clique of universal vertices. We have not compared the two 20-vertex graphs. The displayed construction and proof permit direct verification.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), 29 December 2026.

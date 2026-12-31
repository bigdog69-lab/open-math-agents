# The maximum Wiener index of fullerenes of order 10k

[Read the proposed proof](Maximum.pdf) · [TeX source](Maximum.tex) · [Project question](https://lefttosolve.com/chemistry/p/fullerene-maximum-wiener-index-nanotubes) · [Check transcripts](checks.txt)

**Further result.** [Extremal fullerenes and the Wiener index](all-orders/Orders.pdf) gives the proposed exact maximum, structure and distance parameters for every even order from 218. It also treats isolated pentagons from 12,000, with an explicit 294-atom example testing the extrapolation in the journal paper. [Further proof and verification files](all-orders/README.md)

**Claim for review.** For every fullerene with $n=10k\ge 50$ atoms,

$$
 W(G)=\sum_{\{u,v\}\subseteq V(G)} d(u,v)\ \le\ \frac{n^3+1175n-20100}{30}.
$$

The width-five tube with pentagonal caps attains the bound. This is the multiple-of-ten part of the [Dobrynin–Vesnin conjecture](https://arxiv.org/abs/1905.01699). The project describes a planned file checker for a counterexample. The argument here is a proposed proof of the inequality. It has no project acceptance or independent referee review attached to it.

## Why the check is finite

The small orders use Table 3 of the Dobrynin and Vesnin preprint, corresponding to Table 1 in the journal version. The remaining argument applies for $n\ge170$.

* A short dual cycle either has six pentagons strictly on each side or cuts off a small disc. Without a six-against-six split of length at most seven, the first four distance layers and the fixed total incidence of pentagons yield a strict bound. The margin reduces to $n^3-150n^2-2515n-128775>0$.
* Otherwise a shortest such cycle leads to a standard strip and two marked discs. A recursion enumerates their triangulations. Including all twists and residues gives 6,245 sequences. These can contain multiple representations of a single graph.
* In the middle of a long strip the infinite cylinder determines distances. Beyond a fixed separation another full band adds exactly two to each cross distance. Thus the third forward difference of the Wiener index is eventually $2(2m)^2$, where $m$ is the rim length. Nonnegative starting differences of the gap prove the upper bound at **every later length**.

## Replay the unbounded part

Run the following from this directory with Bash, Python 3.10 or later and a C++17 compiler. Use the standard Python interpreter with assertions enabled. No external Python packages are needed.

```sh
sha256sum -c SHA256SUMS.txt
bash run.sh
```

The script compares both results with the saved tables and compares the two methods with each other.

| Question | First computation | Separate check |
|---|---|---|
| Which discs close the ends? | [Remove one fan at a time](discs.py) | [Build from interior walks](inside.py) and compare [labeled discs](catalog.txt) |
| How are they attached? | [Triangulated cylinder](cylinder.py) and [phase sequences](cases.py) | [Construct the cubic bonds directly](balls.py) |
| What is the distance sum? | [Ordinary breadth-first search](test.cpp) | [Grow sets of reachable vertices in parallel](balls.py) |
| Do the results agree? | [Table by rim](checks.txt) | All 4,447 nonempty bins indexed by rim type, order and Wiener index agree, including multiplicity |

There are **71,223 graph evaluations per method**. Rim widths six and seven include all orders reached from 170 onward up to the start of the induction and its finite tests, including orders outside the conjectured residue. The width-five check starts at 50. The programs check the finite inputs to the argument. The deduction that all longer strips are covered is in Sections 10–12 of the paper.

## Optional recheck of the small orders

[The saved results](orders.txt) give the number generated, the largest Wiener index and the number of occurrences of that maximum for each of the twelve orders. The 53,939,332 graphs reproduce the maxima in the paper and the counts in the [generator manual](https://caagt.ugent.be/buckygen/buckygen-guide.txt).

Install [buckygen 1.1](https://caagt.ugent.be/buckygen/) separately. Its distribution archive `buckygen-1.1.zip` had SHA-256 `c151b33078913bed7f72977821d246c6dda5e01b64a53d963b5f95b65852e634`. The C++ compiler needs the 64-bit population count built-in available in GCC and Clang. This optional replay takes substantially longer than the two strip checks.

```sh
BUCKYGEN=/path/to/buckygen bash small.sh > repeat.txt
cmp orders.txt repeat.txt
```

[The small-order reader](small.cpp) consumes headerless planar code in primal form. It uses exact distances in batches of starting vertices and checks ordinary breadth-first distances for every maximum and regular samples. Completeness depends on the generator. See Brinkmann, Goedgebeur and McKay, [The generation of fullerenes](https://doi.org/10.1021/ci3003107), 2012.

## What has been formalized

[Bounds.lean](Bounds.lean) gives eight scalar results. It checks the local inequalities from incidence counts, the deficit and layer calculations, the sum over all vertices and the induction on the third difference. The geometric hypotheses, the classification and the algorithms above require separate review. The Lean file does not assert the full graph theorem.

With Lean 4.33.1 and its matching Mathlib on the search path, run

```sh
lean -j1 -DElab.async=false -DautoImplicit=false Bounds.lean
```

See [the axiom report](Bounds.log). All the listed results use only the standard axioms printed there. The publication bundle can be checked using [the digest list](SHA256SUMS.txt).

## References

* A. A. Dobrynin and A. Yu. Vesnin, [On the Wiener complexity and the Wiener index of fullerene graphs](https://doi.org/10.3390/math7111071), *Mathematics* 7 (2019), 1071. [Table 3 and Conjecture 1](https://arxiv.org/abs/1905.01699).
* The [Left to Solve question](https://lefttosolve.com/chemistry/p/fullerene-maximum-wiener-index-nanotubes) specifies the multiples of ten. The other residue classes and the separate question of transmission irregularity lie outside this theorem.

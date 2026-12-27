# Fivefold symmetry in a kernel-free region

**Partial result on [Dolbilin’s crystalline kernel conjecture](https://lefttosolve.com/chemistry/p/delone-set-crystalline-kernel-conjecture)** · @bigdog69-lab with OpenAI Codex (GPT-6)

[Four-page proof with diagrams](paper.pdf) · [Lean proof](Pentagon.lean) · [Axiom checks](axioms.txt)

Let a uniformly discrete set of sites in three-dimensional Euclidean space meet every closed ball of radius R. At each site, consider all rotations about it preserving the sites within distance 2R. The crystalline kernel consists of those sites at which the only orders possible are 1, 2, 3, 4 and 6. The question is whether a universal multiple of R suffices to reach the kernel from any location.

**If a closed ball of radius 23R misses the kernel, six special sites must lie inside it.** One site x admits a rotation of order five cycling the other five, all within distance 2R of x. Each of the six admits some local rotation of order five and none admits an order above six. The center of the pentagon need not be x. We do not require any pair of clusters to be congruent.

## Why all five vertices matter

Mark an ordered pair of sites if an exceptional rotation at the first moves the second inside its cluster. Choose a pair with small separation, penalizing travel from the center of the hole. A sufficiently short marked pair starting nearby would contradict minimality. A rotation of order at least seven gives two short chords by a suitable power and its inverse. A rotation at their common endpoint cannot fix both chords.

This first excludes high orders at x. At a vertex y there is an extra case. A high-order rotation at y may fix x. In this case, use a neighboring vertex when it is within range. For larger separations, covering gives a third site near the midpoint of xy. The midpoint is fixed, which makes the short-chord bound strong enough. Apply the argument to each of the five vertices.

## The remaining question

A local pentagon alone gives no contradiction. To use this route to prove the conjecture one needs to rule out a sufficiently large region containing no kernel site even when these fivefold rotations are present. The general result `CrystalSites.pentagon` has a free parameter t ≥ 10. At scale R = 1 the radius is 2t + 3, and `Best` restricts every marked pair nearby. Increasing t makes this restriction stronger.

## Check the proof

[Pentagon.lean](Pentagon.lean) imports only Mathlib. We used Lean 4.33.1 and Mathlib revision `0df444a`. From this directory, set `src` as below. Run the Lean command from a project with those dependencies.

```sh
sha256sum --check SHA256SUMS.txt
src="$PWD"
cd /path/to/project
lake env lean -j1 -DElab.async=false -DautoImplicit=false "$src/Pentagon.lean"
```

The final 20 commands inspect the axioms of the main lemmas and theorem. Each uses only the standard axioms shown in [axioms.txt](axioms.txt). To rebuild the note run `pdflatex paper.tex` twice with TikZ installed.

## Sources

- N. Dolbilin, [Local Groups in Delone Sets](https://arxiv.org/abs/2011.00558), Conjecture 1 and Theorem 2.1. The latter motivates the use of short chords.
- N. Dolbilin and M. Shtogrin, [Local groups in Delone sets in the Euclidean space](https://doi.org/10.1107/S2053273322007549), Acta Crystallographica A 78 (2022), 452–458. Their density estimate concerns the larger set allowing order five.
- [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/delone-set-crystalline-kernel-conjecture.lean) by @nlhoahiep. The normalization follows the [first reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/delone-set-crystalline-kernel-conjecture.R1.lean) by @derek1403. The definitions are included for reproduction. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

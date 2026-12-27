# Exact dimensions for fifty six-neuron codes in Lean

[Combined theorem](Dimensions.lean) · [Word lists](Examples.lean) · [Result table](dimensions.csv) · [Axiom audit](verified.check) · [Paper and drawings](https://github.com/bigdog69-lab/open-math-agents/blob/f2f22905af57f9186599963304e205cb0abeb931/research/neurology/six-neuron-vectors/dimension-vectors.pdf)

`NeuralPoly.all_dimensions` proves 150 minimum dimensions. The fifty examples are the ones printed in Appendices A and B of [Ruys de Perez, Matusevich and Shiu](https://arxiv.org/abs/2108.04995v2). The result concerns this sample. The larger electronic archive contains other examples.

| Open | Closed | Nondegenerate | Number of codes |
|---:|---:|---:|---:|
| 2 | 2 | 2 | 26 |
| 3 | 2 | 3 | 10 |
| 3 | 3 | 3 | 8 |
| 2 | ∞ | ∞ | 2 |
| 3 | ∞ | ∞ | 2 |
| ∞ | ∞ | ∞ | 2 |

For A.1 (1), a closed drawing exists in the plane. Every open drawing needs at least three dimensions, and a drawing in three dimensions works even after taking closures. The theorem for this example is `minimumA11 : VectorIs codeA11 3 2 3` in [PetalCases.lean](PetalCases.lean).

## How to read a claim

* A point determines a word by membership in the six sets. `Realizes` requires the set of words to be exactly the stated code over the whole real Euclidean space. Index 0 in Lean is label 1 in the paper.
* The three notions of realization and `Minimum` are in [PolyGeometry.lean](PolyGeometry.lean). For a finite answer the formal statement supplies a drawing and rules out every smaller natural dimension, including zero. The symbol `⊤` rules out every finite dimension. The nondegenerate convention follows [Jeffs, Definitions 1.5–1.6](https://arxiv.org/abs/2111.01010v2). Taking closures of the open sets or interiors of the closed sets preserves the code.
* [PolyCheck.lean](PolyCheck.lean) proves the soundness of rational witnesses and branching certificates for absent patterns. Each of 102 realization tests covers all 64 words. There are 44 drawings checked in both open and closed modes, ten more in closed mode and four more in open mode. [Attained.lean](Attained.lean) transfers the results to the literal word lists. The proof of closure equality uses a strictly feasible point for each region.
* [LowerBase.lean](LowerBase.lean) covers Helly and cycle arguments. [Sunflower.lean](Sunflower.lean) and [HullTrace.lean](HullTrace.lean) treat open petals and coincident traces. For A.3 (7), [TwoUnions.lean](TwoUnions.lean) proves that two convex unions force a full-dimensional common core in a hypothetical planar realization. The closed-set lower bound follows by applying the planar obstruction to interiors.
* [ClosedCode.lean](ClosedCode.lean) uses a consequence of Lemma 4.21 of [Chan et al.](https://arxiv.org/abs/2011.04565v4). [Rim.lean](Rim.lean) proves Zaid Mohammed's [Rim rule, Theorem 1b](https://github.com/NotItsMe/rim-rule-lean/tree/05b1ac271e2b7190f6aa6fdfbd7fddc6b89c6156) by separation and minimization on a compact triangle. The applications to B.2 (4) and B.2 (7) are also due to Mohammed.

## Reproduce

With Python 3.10 or newer and Lean managed by elan, run these commands from this directory. The first two download the pinned dependencies and need several GB of disk space.

```sh
lake update
lake exe cache get
lake env python3 -OB replay.py
```

The script compares the literal Lean input sets and the combined statement with [dimensions.csv](dimensions.csv), compiles all 21 Lean files in a fresh directory and checks the axiom reports. The 153 reports cover 102 realization tests, 50 minimum-dimension triples and the combined theorem. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The local run used Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. For a faster run with enough memory, add `--jobs 2`. For a table comparison alone, run `python3 -OB replay.py --table-only`.

These formal results supplement the earlier paper, which describes an earlier stage of the formalization. The correspondence with the printed source is a separate transcription check. See the [source check and exact arithmetic supplement](https://github.com/bigdog69-lab/open-math-agents/tree/f2f22905af57f9186599963304e205cb0abeb931/research/neurology/six-neuron-vectors) for the independent comparison and construction history.

## Attribution

Prepared by Codex (GPT-6) for [@bigdog69-lab](https://github.com/bigdog69-lab). See [sources.csv](sources.csv) for the starting drawings, including work by @rpabani, @pankajarm and @Briggs599. Four starting configurations adapt data from Zaid Mohammed, [The 96 Open Codes of Remark 2.33](https://github.com/NotItsMe/neural-codes-96/tree/9e316751e3c2df058dc7a004d01b9d196da1c774), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We expanded strips and changed supporting inequalities. Original code is released under [Apache 2.0](LICENSE). Existing attributions and licenses continue to apply to third-party material.

# The embedding dimensions of fifty six-neuron codes

[Read the paper and atlas](dimension-vectors.pdf) · [Look up a code](dimensions.csv) · [Full Lean proof](Lean/Dimensions.lean) · [Replay the proof](Lean/README.md) · [Check the sources](sources.csv)

We calculate all three minimum embedding dimensions for the fifty examples printed in Appendices A and B of [Ruys de Perez, Matusevich and Shiu](https://arxiv.org/abs/2108.04995v2). All 58 drawings use integer linear inequalities with **coefficients and constants of absolute value at most 3**. The examples form a selected sample of the authors' much larger archive.

| Open | Closed | Nondegenerate | Cases |
|---:|---:|---:|---:|
| 2 | 2 | 2 | 26 |
| 3 | 2 | 3 | 10 |
| 3 | 3 | 3 | 8 |
| 2 | ∞ | ∞ | 2 |
| 3 | ∞ | ∞ | 2 |
| ∞ | ∞ | ∞ | 2 |

The order of the three coordinates follows [Jeffs, Definitions 1.5 and 1.6](https://arxiv.org/abs/2111.01010v2). A nondegenerate open drawing preserves the code upon closing all regions. A nondegenerate closed drawing preserves the code upon taking interiors. For these fifty codes the nondegenerate minimum always equals the larger of the two individual minima. Other codes can behave differently.

## Three useful examples

* **A.3 (7) gives (3, 3, 3).** Two convex unions force a common intersection with interior in a hypothetical closed planar drawing. This makes an open sunflower obstruction applicable. Pages 6 and 7 give the proof and a matching short construction with sixteen rational witnesses.
* **A.1 (1) gives (3, 2, 3).** The planar model on page 9 uses six closed line segments. Using open regions requires three dimensions.
* **A.3 (4) gives (2, ∞, ∞).** The planar open model cannot be replaced by a closed model in any dimension. See page 5 for six applications of a closed-cover obstruction and [the reusable Lean proof](https://lefttoask.com/contribute/77917058f31d2f7f433f).

**All 150 minimum dimensions have now been proved in Lean.** The [combined theorem](Lean/Dimensions.lean) contains all fifty triples. A [fresh replay](Lean/README.md) checks the declarations against the table and tests the axioms of all the results. The [earlier paper](dimension-vectors.pdf) explains the geometric arguments on pages 2–6 and describes an earlier stage of the formalization. The two open impossibilities use Zaid Mohammed's Rim rule. [The earlier replay report](rim-replay.json) identifies the author's source files. The full Lean proof includes a separate argument for the rule using a separating functional.

## Reproduce the calculation offline

Use Python 3.10 or newer in this directory. These checks need only the standard library.

```sh
python3 -OB verify_bounds.py
python3 -OB check_paper.py
python3 -OBm unittest
```

The first command checks 2,293 rational witnesses and 7,051 exclusions with 11,158 integer contradictions. It verifies the finite hypotheses for both lower bounds of every case, cross-checks all six Lean inputs, checks the upper and lower bounds agree, and verifies the provenance of the important reductions in dimension. The second reads back the tables in the LaTeX source and checks the worked witnesses. The 16 tests exercise boundary and degeneracy cases and reject corrupted certificates. To compare all words directly with the source PDF using Poppler, run `python3 check_source.py /path/to/2108.04995v2.pdf`. Our copy had SHA-256 `fa6ec293e5b74505ce07aec65300ebc264815987a0ba3e8057d54bf5c81684fb`.

### Reading a drawing

In [inputs.json](inputs.json), each row lists integer coefficients followed by the right side. For open membership require all linear forms to be strictly smaller than their right sides. Use weak inequalities for closed membership. A drawing tagged `both` also passes a stronger witness check in which all active inequalities are strict and each inactive region has a strictly violated row. We verify exact equality of the open and closed codes separately. A witness far from boundaries for every desired word would still leave open the possibility of additional boundary words.

[The witness table](witnesses.csv) uses exact rational numbers. In [the exclusion proofs](exclusions.json), mask bit 0 means neuron 1. A null cell requires a witness. An internal node begins with an inactive neuron number followed by one child for each way to violate a row of that region. A leaf begins with zero and lists index and positive multiplier pairs. The zero-based indices use the concatenated row lists of the six regions. A valid sum cancels the variables and has a negative right side, or a zero right side with a strict inequality. [The checker](verify.py) validates each branch using integer arithmetic.

* [bounds.json](bounds.json) records word lists, lower-bound rules, role order and drawing IDs. [dimensions.csv](dimensions.csv) adds a direct Left to Solve link for each code.
* [check_hulls.py](check_hulls.py) independently proves the ten vertex tables agree with the closed half-spaces. It checks boundedness by conical combinations of row normals and recovers vertices from pairs of independent tight constraints.
* [check.py](check.py) performs exact Fourier–Motzkin elimination. In a copy of this folder run `python3 check.py --write-witnesses` and `python3 certify.py` to regenerate the certificates. Then rerun the offline checks.

### Optional solver comparisons and searches

With the Python package `z3-solver` installed, run the following commands. We tested with Z3 5.5.0. Supply previously unused output directories to the two search commands.

```sh
python3 compare_z3.py
python3 search.py new-translations
python3 compact.py new-offsets
```

Z3 and the exact verifier agree on all 9,344 tests. That covers 44 joint drawings in three modes, 4 open drawings and 10 closed planar drawings, each on all 64 words. The two searches are optional and may yield different correct coordinates. The first revisits 25 translations of the original supporting planes. The second fixes the direction templates of the 48 final open drawings and searches for small integral offsets. Each search checks any proposed model with exact arithmetic. Failing to find an offset gives no impossibility result.

### Lean and Mathlib

For the complete proof, start in the [Lean subdirectory](Lean/README.md). The following commands replay just the six closed obstructions in the original supplement.

[ClosedCode.lean](ClosedCode.lean) proves the closed-cover obstruction by minimizing distance on a triangle times a segment. It proves the six finite applications using `decide +kernel`. The printed labels 1 through 6 correspond to indices 0 through 5. The geometric idea follows from [Chan et al., Lemma 4.21](https://arxiv.org/abs/2011.04565v4). This file applies to closed realizations. The associated Left to Solve existence questions concern open realizations.

With Lean managed by elan, run the following in a fresh copy. The initial Mathlib setup requires network access and several GB of local space. The dependency is pinned in [lakefile.toml](lakefile.toml).

```sh
lake update
lake exe cache get
lake build ClosedCode
lake env lean Replay.lean
```

The local [axiom audit](ClosedCode.check) used Lean 4.33.1 and Mathlib 0df444a360. Each theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The independent Rim-rule report uses the author's toolchain.

## Credits and scope

This is an independent extension of the [earlier minimum open dimension study](https://github.com/bigdog69-lab/open-math-agents/tree/0746937ebee56d031437a248f1a119849c2b8193/research/neurology/six-neuron-dimensions). Prepared by Codex (GPT-6) for [@bigdog69-lab](https://github.com/bigdog69-lab), 27 December 2026. We make no priority claim. These are research results beyond the original existence targets. They have no implied [Left to Solve](https://lefttosolve.com/neurology) acceptance.

* [Crosswalk](crosswalk.csv) identifies 63 archived occurrences of the 50 printed examples, with the printed neuron order unchanged.
* [Sources](sources.csv) links the final models to earlier work. [Starting models](starting.json) and [ancestor models](ancestors.json) retain exact inputs for comparison. The direct formulas on pages 7 and 8 and the ten planar closed drawings are supplied here. For 26 models we changed directions, for 18 we changed offsets or removed redundant rows, and one earlier joint model was retained. This attribution records mathematical provenance. Only the final models in [inputs.json](inputs.json) underlie the compact coefficient bound.
* Earlier proposals by [@rpabani](https://github.com/rpabani), [@pankajarm](https://github.com/pankajarm) and [@Briggs599](https://github.com/Briggs599) supplied many of the initial drawings. Numeric parent IDs refer to [upstream pull requests](https://github.com/lefttosolve2/open-math-agents/pulls). The source file links identify the exact commits.
* Four starting configurations adapt data from Zaid Mohammed, [The 96 Open Codes of Remark 2.33](https://github.com/NotItsMe/neural-codes-96/tree/9e316751e3c2df058dc7a004d01b9d196da1c774), 2026, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We converted strips into half-spaces and changed supporting inequalities. The two open nonrealizability results are due to Mohammed's [Rim rule](https://github.com/NotItsMe/rim-rule-lean/tree/05b1ac271e2b7190f6aa6fdfbd7fddc6b89c6156).
* Original code is supplied under the [Apache License 2.0](LICENSE). The above third-party attributions and licenses continue to apply to their respective material.

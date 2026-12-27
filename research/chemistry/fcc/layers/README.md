# Counting contacts between two triangular layers

**Update.** The [new written proof](comparison/paper.pdf) covers arbitrary sizes and preserves each contact count separately. [Lean results and a calculator for two contact goals](comparison/README.md) accompany it. Formal verification of the new geometric argument is still in progress. The results and open ranges below describe the earlier version.

[Eight-page paper](paper.pdf) · [Lean proof](Layers.lean) · [Axiom audit](axioms.txt) · [Calculator](layers.py) · [Paper source](paper.tex)

Place two layers of unit-diameter balls at vertical distance √(2/3). Count contacts **within the first layer and between the two layers**. Contacts inside the second layer have weight zero. The question is whether a triangular grid, with the second layer over one family of holes, can always match this score for arbitrary separated sets of the same sizes.

This is step R2.H2 of the [truncated-octahedron problem](https://lefttosolve.com/chemistry/p/truncated-octahedron-clusters-most-contacts). The full comparison and the three-dimensional conjecture remain open.

## What is proved

- For every first size **p ≥ 1** and second size **q ≥ 0**, two integer tests suffice to decide if a target charge is attainable on this lattice. Page 4 gives both tests. The proof includes the matching upper bound and a construction.
- For **p = q**, the exact maximum over arbitrary layers is **6p − m − ⌈m/2⌉**, where m is the least nonnegative integer with 12p ≤ m² + 3. Seven sites in each layer give a maximum of 28.
- Page 5 gives the exact maximum over arbitrary layers whenever **p or q is at most 3**, **p − 2 ≤ q ≤ p + 1**, **q + ⌊m/2⌋ ≤ p** or **p + ⌈m/2⌉ ≤ q**.
- For **every** p and q, if each first-layer site has three second-layer contacts, a lattice pair can match or improve the charge. This includes disconnected first layers whose components can have different orientations. Exposure of at least three second-layer sites also forces **3(q − p) ≥ m + 3**.

The proof of the upper bounds uses separation within each layer. The examples attaining the bounds also satisfy the required separation between the layers.

## Run the calculator

With Python 3.10 or later and only the standard library, run

```sh
python3 layers.py 7 7
python3 layers.py 102 106 --sites --xyz trial.xyz > trial.json
python3 check.py
```

The score calculation uses integer arithmetic and logarithmically many feasibility decisions. Requesting coordinates additionally constructs the patches. The two outputs in the second example match [the exact site indices](102-106.json) and [the XYZ file](102-106.xyz). This is a useful test of rounding. The first test misses 564, the second finds it, and both exclude 565 on the lattice. The unrestricted maximum at those sizes is a separate question.

**Coordinates.** For site (i,j) and layer z = 0 or 1 the Cartesian position is ((6i + 3j + 3z)/6, √3 (3j + z)/6, √(2/3) z). The XYZ file rounds these positions for visualization and uses generic sites X. Use integer indices for exact contacts.

[check.py](check.py) compares the shortcut against direct optimization over the two integer losses, then recomputes distances without using a lattice neighbor table. [Test output](checks.txt) records 14,215 arithmetic comparisons and 1,807 metric checks. The calculator is a separate implementation of the mathematical construction.

## Check the proof

In a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) with Lean 4.33.1, supply the actual path to the file.

```sh
lake env lean -j1 -DElab.async=false -DautoImplicit=false /path/to/Layers.lean
```

The only import is Mathlib. The 22 audits report only `propext`, `Classical.choice` and `Quot.sound`. Key theorems are `Interface.two_tests`, `PlanePair.sharp_real`, `PlanePair.equal_layers` and `PlanePair.saturated_comparison`. The theorem `LayerComparison.reduced` is conditional on the explicit outstanding inequality H4. The last two pages explain why saturation needs no such hypothesis and what remains for general pairs.

## Project files and sources

The [project reduction and three proofs](https://github.com/bigdog69-lab/open-math-agents/commit/02250ea47a568cc6f5c35eea9252b9b44ae54383) passed the project checker locally. The standalone proof adds the embedding, exact real optima, exposed-site bound and saturated case.

By **bigdog69-lab** with OpenAI Codex (GPT-6), 27 December 2026. The root was formalized by vmancier from [C. Strachan, Conjecture 2](https://arxiv.org/abs/2609.31331). We use [drdedge's reduction](https://github.com/lefttosolve2/open-math-agents/pull/376177) and adapt its ramp sums and [minimumnz's sector proof](https://github.com/lefttosolve2/open-math-agents/pull/17353) of Harborth's inequality. See [NOTICE](NOTICE), [LICENSE](LICENSE) and [checksums](SHA256SUMS.txt).


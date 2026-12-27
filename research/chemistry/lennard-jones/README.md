# Separation in free Lennard-Jones clusters

We use the pair potential V(r) = r⁻¹² − r⁻⁶ in three dimensions, for distinct points without constraints. The proposed lower bound on the minimum distance is one. See Kiessling and Wales, [equation (12)](https://arxiv.org/abs/2511.15008).

## Strict separation for fourteen particles by computer-assisted proof

For **fourteen distinct stationary particles with energy at most −11.96**, all pair distances exceed one. Every global minimum at order fourteen meets this hypothesis. The [proof note](fourteen/paper.pdf) gives a piecewise linear velocity and a combination of spherical and damped circular averages. [Order14.lean](fourteen/Order14.lean) proves the result conditional on two explicit scalar inequalities. An [external exact arithmetic verifier](fourteen/README.md) checks the two inequalities using rational tails and 970,839 finite boxes. The higher orders remain open here.

## Strict separation for thirteen particles in Lean

For **thirteen distinct stationary particles with energy at most −11.08**, every pair distance exceeds one. This includes **every global minimum at order thirteen**. The [proof note](shell13/paper.pdf) explains the comparison with a rounded icosahedron and the two spherical frequencies. [Shell13.lean](shell13/Shell13.lean) checks the theorem from the energy definition. See [verification and search scripts](shell13/README.md).

This extends the [project proof through twelve by sturdy4days](https://github.com/lefttosolve2/open-math-agents/blob/8259ec092c35fed91c64e17534becb7416e26e5c/proofs/lennard-jones-cluster-minimal-pair-distance.R1.H1.lean). The all-size problem remains open here.

## Complete Lean proof through eight

For any **stationary** cluster with 2 ≤ N ≤ 8 every pair distance exceeds one. The [five-page note](axial-eight/paper.pdf) explains how ten rational checks suffice. The [standalone proof](axial-eight/README.md) includes the first variation, continuous inequalities and finite table. See also the [three project files](../formal/lj-eight-batch/README.md).

## Global minimizers at every size

The [uniform bound](uniform-882/README.md) gives **d > 441/500 = 0.882** for any finite N ≥ 2 in three dimensions. It uses global minimality. The [research note](uniform-882/paper.pdf) derives an extra inequality by moving the endpoints of a closest pair in opposite transverse directions. Two computer-assisted checks verify the remaining inequalities. The full argument awaits review.

[Stability.lean](Stability.lean) proves the transverse constraint from the project energy using only pair distances. It also proves the edge-length condition of Zhang and Cui used in the reinsertion step. Compile it with Lean 4.33.1 and the Mathlib revision given in the [main guide](../README.md). The [axiom audit](StabilityAxioms.txt) covers the five principal theorems. The [wiki entry](https://wiki.lefttosolve.com/api/knowledge/insights/360d5a6d48c31bc8b556) and [Lean contribution](https://lefttoask.com/contribute/a0aa3406df846cc2a12c) are public.

- `LJStability.stability` proves nonnegative quadratic variation for arbitrary velocities in a real inner product space.
- `LJStability.distanceStability` specializes to any two particles in three dimensions and constructs the transverse frame internally.
- `LJStability.traceStability` treats arbitrary real labels on the particles. It sums the second variation over a spatial orthonormal basis.
- `LJStability.shortCrossing` shows that a nonconstant labelling separates the ends of some edge whose sixth power of length is at most 22/5. Binary labels give connectivity.

## Stationary points at small sizes

The [two-site argument](two-point/README.md) gives **d > 1.01 through 11 sites**, **d > 1.0025 through 12** and **d > 1.00164 through 13** in three dimensions. Read the [paper](two-point/paper.pdf), [interval verifier](two-point/replay.py) and [Lean reduction](two-point/TwoPoint.lean). The project hosts the [Lean contribution](https://lefttoask.com/contribute/211e70a7d48c4d81dafa).

| Argument | Range starting at two | Conclusion |
| --- | --- | --- |
| [Cut through the midpoint](Seven.md) | Through 7 | d > 1 |
| [Endpoint forces and rounded depths](Eight.md) | Through 8 | d > 1.003 |
| [Cuts that skip a shallow prefix](Nine.md) | Through 9 | d > 1.001 |
| [Variance of crossing distances](Ten.md) | Through 10 | d > 1.001 |
| [Two-site inequalities](two-point/README.md) | Through 11 | d > 1.01 |
| [Two-site inequalities](two-point/README.md) | Through 12 | d > 1.0025 |
| [Two-site inequalities](two-point/README.md) | Through 13 | d > 1.00164 |
| [Crossing counts](Eight.md) | Through 18 | d > 0.884 |
| [Equal spherical caps](Eight.md) | Through 20 | d > 0.881 |
| [Force-weighted spherical caps](WeightedCaps.md) | Through 21 | d > 0.881 |

These are mathematical arguments for stationary configurations, which include global minimizers. The first seven rows give the conjectured threshold. The strict bound d > 1 for stationary clusters through eight has a complete Lean proof. The larger sizes combine analytic arguments with exact calculations. The corresponding project reduction uses the first row and asks for additional estimates at larger sizes.

## Reproducibility

Use Python 3 with assertions enabled. The scripts use exact fractions. The eight-particle check enumerates 87,979 pairs of rounded projection profiles. The weighted cap check covers 1,849 rational boxes.

```sh
python3 check_constants.py
python3 Cut8.py
python3 caps.py
python3 WeightedCaps.py
```

Lean 4.33.1 checks arithmetic, cut counts, the rounded enumeration and the equal-cap constants. The weighted cap bounds also have a separate Lean check. Run the following in this directory.

```sh
lean -o LJScalars.olean LJScalars.lean
LEAN_PATH=. lean LJCheck.lean
lean -o StationaryChecks.olean StationaryChecks.lean
LEAN_PATH=. lean VerifyStationary.lean
LEAN_PATH=. lean -o WeightedCaps.olean WeightedCaps.lean
LEAN_PATH=. lean WeightedCheck.lean
```

The two Lean contributions are available on [Left to Ask for the first cut](https://lefttoask.com/contribute/0763978ebb54d9c0299c) and [for the enumeration](https://lefttoask.com/contribute/1f24f20faaefe2822e3e). The wiki labels them unverified pending its own review.

## Nine-particle extension

The [wiki argument](https://wiki.lefttosolve.com/api/knowledge/insights/b86c97d5d06e0cc53859) and [Lean certificate](https://lefttoask.com/contribute/9d37b1a9bb56f3a6b6fb) are submitted for review. The kernel checks the rounded bounds and proves all sorted bin profiles fall in boxes excluded by a cut. The force identity and geometry for nine particles are analytic. An independent C++ implementation uses GMP to rebuild the tables and visits 1,365,978,770 pairs of profiles across both distance intervals. The Python checker visits 3,030 boxes including 1,535 terminal boxes.

```sh
lean -o Nine.olean Nine.lean
LEAN_PATH=. lean AuditNine.lean
python3 CheckNine.py
c++ -O3 -std=c++17 ExhaustiveNine.cpp -lgmpxx -lgmp -o check9
./check9
```

## Complete proof through seven particles

[Seven.lean](Seven.lean) reproduces the project energy and optimality definitions under LJProject. The first variation is proved by differentiating rational functions of squared distances and using distinctness in a neighborhood of zero. The theorem LJ.optimalBalance holds for any ordered pair and any fixed subset of a global minimizer of any size. The theorem LJ.separationThroughSeven gives strict separation above one for every pair through seven. See the [project contribution](https://lefttoask.com/contribute/d15ca1088f319c53bed1).

## Ten-particle estimate

The [written argument](Ten.md) uses [geometric estimates in Lean](Rows.lean) and a finite search. The project has the [argument](https://wiki.lefttosolve.com/api/knowledge/insights/191380330914c804315f) and [geometric lemmas](https://lefttoask.com/contribute/6e7b9a53c1ec5c59f395) for review.

CheckTen.py visits 75,873 nodes. VerifyTen.cpp uses different arithmetic bounds, a different order of splitting, and affine inequalities for the sum of interior coordinates. It counts 331,595,569,631,537 sorted profiles covered by terminal boxes in each interval, checked against binomial coefficients. The two searches use exact arithmetic. The ten-particle result is not fully formalized.

```sh
python3 CheckTen.py
c++ -O3 -std=c++17 VerifyTen.cpp -lgmpxx -lgmp -o verify10
./verify10
```

For both Lean files use Lean 4.33.1 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). Run these commands in this directory with the Mathlib checkout and all its dependencies on LEAN_PATH. The [axiom reports](LeanReports.txt) include the two proposed proof files in the formal directory. Only the usual propext, Classical.choice and Quot.sound occur.

```sh
lean -o Seven.olean Seven.lean
LEAN_PATH=".:${LEAN_PATH}" lean AuditSeven.lean
lean -o Rows.olean Rows.lean
LEAN_PATH=".:${LEAN_PATH}" lean AuditRows.lean
```

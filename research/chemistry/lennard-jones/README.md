# Separation in free Lennard-Jones clusters

We use the pair potential V(r) = r⁻¹² − r⁻⁶ in three dimensions, for distinct points without constraints. The proposed lower bound on the minimum distance is one. See Kiessling and Wales, [equation (12)](https://arxiv.org/abs/2511.15008).

| Argument | Range starting at two | Conclusion |
| --- | --- | --- |
| [Cut through the midpoint](Seven.md) | Through 7 | d > 1 |
| [Endpoint forces and rounded depths](Eight.md) | Through 8 | d > 1.003 |
| [Cuts that skip a shallow prefix](Nine.md) | Through 9 | d > 1.001 |
| [Crossing counts](Eight.md) | Through 18 | d > 0.884 |
| [Equal spherical caps](Eight.md) | Through 20 | d > 0.881 |
| [Force-weighted spherical caps](WeightedCaps.md) | Through 21 | d > 0.881 |

These are mathematical arguments for stationary configurations, which include global minimizers. Only the first three rows give the conjectured threshold. The geometry and calculus remain to be formalized. The corresponding project reduction uses the first row and asks for additional estimates at larger sizes.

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

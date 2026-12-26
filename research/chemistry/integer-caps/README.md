# From the two spherical geometry conditions to integer configurations

[Lean proof](CapGeometry.lean) · [Public contribution](https://lefttoask.com/contribute/f94d75830adc8eb2e609) · [Original paper and first verifier](../two-atoms/README.md) · [Recorded checks](RESULTS.txt)

This is a second route through the two conditions of [drdedge's reduction](https://github.com/lefttosolve2/open-math-agents/pull/355617) of the [two touching atoms question](https://lefttosolve.com/chemistry/p/touching-close-packed-atoms-share-four-neighbours). Both conditions follow from explicit finite searches. The C++ searches and independent Python trace checker below exclude all cases. The Lean files prove both geometric implications. The Lean kernel has now also checked both integer statements. A [complete proof of the original problem](../four-neighbours-lean/README.md) uses the same cases. This work by @bigdog69-lab with Codex is available for review.

## Checking the count on the original variables

[GridExclusion.lean](GridExclusion.lean) proves the original statement on unsorted integer pairs. If `x a : Fin 11 → ℕ` satisfy `CapGeometry.fits 1774 x a`, then four distinct indices have `x i ≥ 1162`. This is the entire hypothesis of `CapGeometry.finite_count`. The file imports [the four checked cases](../four-neighbours-lean/sources/ContactCount.lean) and repeats the choice of cyclic order and the derivation of the directed inequalities with the definitions in this folder.

With the Mathlib environment below, compile CapGeometry first, then run the following from this directory. The count replay rebuilds the case proofs and can take considerable time. The first command generates the numeric Lean sources with Python 3.10 or later and a C++20 compiler. If the count modules are already built, use the last command alone. See the [replay guide](../four-neighbours-lean/CHECKING.md) for details.

```sh
python3 ../four-neighbours-lean/generate.py
python3 ../four-neighbours-lean/replay.py --count-only
LEAN_PATH=".:$(cd ../four-neighbours-lean/sources && pwd):${LEAN_PATH}" lean GridExclusion.lean
```

The final axiom report is in [RESULTS.txt](RESULTS.txt). No external search results are assumed for this theorem.

## Checking the covering on the original variables

[GridCover.lean](GridCover.lean) proves that no `x a : Fin 12 → ℕ` satisfy `CapGeometry.fits 2269 x a`. This is the entire hypothesis of `CapGeometry.finite_cover`. The proof imports [CoverAnnulus.lean](../four-neighbours-lean/sources/CoverAnnulus.lean), places the twelve pairs in cyclic order and excludes all four ranges of the radial code.

With the same environment and CapGeometry built, run the following commands. The full replay includes the count. If you already ran it, only the last command is needed.

```sh
python3 ../four-neighbours-lean/generate.py
python3 ../four-neighbours-lean/replay.py
LEAN_PATH=".:$(cd ../four-neighbours-lean/sources && pwd):${LEAN_PATH}" lean GridCover.lean
```

## Lean part

Use the project's Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1. In an environment with these dependencies on the search path, run

```sh
lean -o CapGeometry.olean CapGeometry.lean
LEAN_PATH=".:${LEAN_PATH}" lean CheckCapGeometry.lean
```

The second command audits the main declarations. All five report only `propext`, `Classical.choice` and `Quot.sound`. The proof imports Mathlib directly. It assumes no facts from the team's proof files.

* **Local count.** `CapGeometry.finite_count` derives R2.H1 from the following statement. For any eleven integer pairs satisfying `fits 1774`, at least four of their first coordinates are at least 1162.
* **Covering.** `CapGeometry.finite_cover` derives R2.H2 from the nonexistence of twelve integer pairs satisfying `fits 2269`.

Both use the closed rectangle lemma `corners`. The radial coordinate of a direction at height h in a suitable orthonormal frame is 1024√((1−h)/(1+h)). Take the floor x of this quantity. Write t for its longitude in (−π,π], and take the floor a of (π−t) times 131072/(2π). A polar point can have arbitrary longitude. A configuration satisfying `fits B` has 0 ≤ x < B and 0 ≤ a < 131072 for every point.

For a pair take k to be the shorter separation of the two integer longitudes in ticks. Put Q = 2⁴⁸. The integer w = `bound k` satisfies 2w ≤ Q(1 + cos(t−u)). This follows from a quadratic lower bound at 1/1024 of the angle, ten applications of the cosine double-angle identity, then a final allowance for the error of less than one tick in the angular difference. All subtractions in the bound truncate at zero. For each pair at least one choice of p in {x,x+1} and q in {y,y+1} must satisfy

```text
Q(S⁴ + p²q²) + 16S²pqw ≤ Q(3S²(p² + q²) + 8S²pq),    S = 1024.
```

The code tests this condition as `allowed`. A single longitude in an integer configuration is shared by all its pair tests. The radial corner may vary with the pair.

## Finite part

Use Python 3 and a C++17 compiler with 128-bit integers. From this directory

```sh
python3 verify.py --keep traces
python3 replay.py 1 traces/case1.dat
python3 replay.py 2 traces/case2.dat
```

The first command builds the generator, checks controls, writes the traces to a fresh directory and verifies both. The last two commands repeat only the independent check. The traces are reproducible from these sources and the hashes are in [RESULTS.txt](RESULTS.txt). They differ from the continuous-angle traces in the paper.

The verifier calculates all 65,537 values of the bound and checks monotonicity. The integer test is equivalent to the same radial quadratic as in the paper with cosine replaced by 2w/Q − 1. If a unit cell lies in a larger radial interval, any allowed corner of the cell forces an allowed corner of that interval by `corners`. The least allowed shorter gap for a pair of intervals is therefore a necessary lower bound, computed by binary search at each of four corners. For an impossible pair use a gap of 131072.

Sort by integer longitude, breaking ties arbitrarily. Rotations and reversals of the resulting cyclic list preserve its constraints. Thus it suffices to check a least dihedral word of initial radial labels. For equal longitudes cut inside a tie if necessary, lifting the wrapped entries by a full turn. Only differences around a cycle enter the proof. If g is the pair bound, then a later point must have longitude at least g above an earlier point, and the difference in the reverse direction is at least g minus one full turn. A directed cycle with strictly positive sum of lower bounds is contradictory.

The verifier reconstructs the initial interval labels, enforces the quota in the eleven-point case and checks all subdivisions. A cycle may close a prefix without extending it. On complete words it checks both children of every split. The generator supplies only the choices of subdivision and contradictory cycles. The verifier recomputes every predicate from the integer definitions. Invalid traces are tested along with the equator, the pole and two relaxed face-centred cubic configurations.

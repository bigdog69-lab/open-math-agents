# Strict separation for fourteen Lennard-Jones particles

For **fourteen distinct points in three dimensions**, let the energy be the sum of r⁻¹² − r⁻⁶ over unordered pairs. At any stationary configuration with energy **at most −11.96**, every pair distance is **strictly greater than one**. The supplied trial has energy below the threshold. Consequently every global minimizer of order fourteen has this separation.

This is a computer-assisted special case of the [Kiessling–Wales problem](https://lefttosolve.com/chemistry/p/lennard-jones-cluster-minimal-pair-distance). It makes no assumption about the geometry of an optimum. Orders fifteen and higher remain open in this approach.

Read the [11-page proof](paper.pdf) for the argument, error bounds and audit trail. [Order14.lean](Order14.lean) proves the reduction to two explicit real inequalities. [The arithmetic checker](check.cpp) and two Python programs verify those inequalities **outside Lean**. The standalone proof at [order thirteen](../shell13/) is entirely in Lean.

## What changed at fourteen

The proof tests a putative short bond using force balance and a bound on the total energy. A piecewise linear motion replaces the linear part of the earlier clipped velocity field. A sum of six spherical and 22 damped circular contributions gives a nonnegative quadratic form. Each circular contribution uses a complex weight rotating with the signed height of the particle. Grouping the charges leaves one inequality for a single site and another for an external pair.

The pair inequality has three scalar variables. Two heights enter through interpolated coefficients. With the axial gap fixed, the remaining height dependence is quadratic, so a Bernstein coefficient test eliminates one variable before subdivision. See Sections 5–9 of the proof for the analytic tails, coverage, integer arithmetic and interval bounds.

## Reproduce the finite verification

Start in this directory. The proof computation needs Python 3.10 or newer with assertions enabled, its standard library and a C++20 compiler supporting signed 128-bit integers. The reported run used Python 3.12.14 and GCC 14.2.0 on Linux. The input [parameters.txt](parameters.txt) is JSON with rational data. All coordinates use denominator 10,000 and all weights use denominator 10⁹. Generate fresh tables and chart coefficients from the files supplied here.

```sh
python3 -I tables.py poly.txt
python3 -I pack.py parameters.txt blocks.txt
g++ -O3 -std=c++20 -Wall -Wextra -Wconversion -fsanitize=undefined -fno-sanitize-recover=all check.cpp -o strict
./strict poly.txt blocks.txt
```

The checker must report **[0, 624) of 624 pieces**, **970,839 leaves**, **1,941,054 nodes** and maximum depth 27. An optional start and end restrict the run to a half-open interval of chart indices for diagnostics. Omit both for the full proof. See the [recorded output](RESULTS.txt). Progress counts go to standard error.

- [tables.py](tables.py) generates certified degree-ten Taylor data for the exponential, cosine, circular average and spherical average.
- [pack.py](pack.py) checks the trial, repulsive endpoint and both unbounded tails, then constructs the charts with rational arithmetic.
- [arith.hpp](arith.hpp) and [check.cpp](check.cpp) verify whole boxes using fixed-point affine enclosures and binary subdivision. Every box must be certified or split into two certified children. The verifier uses no floating-point calculations.

The written justification and finite checker depend on the accuracy of the chart translation, the implementation and its execution. The following two additional checks help audit that boundary.

## Independent checks

[compare.py](compare.py) reads numerical literals from the Lean file and compares them with the input, including all 28 rows and the translated trial. [audit.py](audit.py) uses mpmath 1.3.0 to evaluate the original sums directly at five points per chart and compare with the enclosures emitted by [samples.cpp](samples.cpp). Site estimates allow for the upper rounding of the constant terms. These samples provide a consistency check only.

```sh
g++ -O3 -std=c++20 -Wall -Wextra -Wconversion -fsanitize=undefined -fno-sanitize-recover=all samples.cpp -o samples
./samples poly.txt blocks.txt >control.txt
python3 -I audit.py parameters.txt control.txt
python3 -I compare.py
```

## What Lean checks

Use Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). In the built Mathlib checkout run

```sh
lake env lean -j1 -DElab.async=false -DautoImplicit=false /path/to/Order14.lean
```

The file imports only Mathlib. The [axiom report](axioms.txt) covers the trial, positivity of the concrete kernel, the exclusion step and the following two conditional theorems.

| Theorem | Conclusion with both scalar inequalities |
| --- | --- |
| `LJFourteen.stationary14` | Strict separation at stationarity when −4E ≥ 47.84 |
| `LJFourteen.order14` | Strict separation for every global minimizer of order fourteen |

The remaining hypotheses in each are `PairPass packet.K charge` and `SitePass packet.K charge` in namespace `LJFourteen`. They are visible assumptions on the theorems. No external result is imported or declared as a Lean axiom. A future full formalization can target these two propositions directly.

## Credit

By **bigdog69-lab** with OpenAI Codex (GPT-6), 27 December 2026. We adapted the [single-frequency proof through twelve by sturdy4days](https://github.com/lefttosolve2/open-math-agents/blob/8259ec092c35fed91c64e17534becb7416e26e5c/proofs/lennard-jones-cluster-minimal-pair-distance.R1.H1.lean) and our [order-thirteen proof](../shell13/). The integer comparison builds on work by drdedge. Further attributions appear in the Lean source. See [NOTICE](NOTICE) and [LICENSE](LICENSE).

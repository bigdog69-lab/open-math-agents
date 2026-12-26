# Two missing valences and the Wiener index

[Four-page proof](paper.pdf) · [Lean source](CarbonExtended.lean) · [Axioms](axioms.txt) · [All 44 comparisons](comparisons.csv) · [Original problem](https://lefttosolve.com/chemistry/p/chemical-graph-minimum-wiener-index-four-regular)

Among connected simple graphs of maximum degree four and fixed order, consider those minimizing the sum of distances over unordered pairs. This is Conjecture 2 of [Knor, Škrekovski and Tepeh](https://arxiv.org/abs/2303.11405).

**What the combined Lean proof establishes**

- Every minimizer of order 5 through 46 is 4-regular. Wangchaohong Ke previously established this range. See [Ke's work](https://doi.org/10.5281/zenodo.25626203) and our [earlier literature notes](../README.md).
- At 47 and 49, every minimizer is 4-regular or has two adjacent degree-three vertices with all other degrees four. The lone degree-two case is excluded by one unit in both comparisons.
- The unrestricted conjecture remains open here. The [separate argument for the last case at 47 and 49](../orders-47-49/README.md) relies on an exhaustive computation and a hand translation into finite formulas. That translation has no role in these Lean theorems. Order 48 is also outside the conclusion.

## Why the extra term matters

For n ≥ 18 put B = n(3n − 23)/2 and write x₊ for the positive part. The bounds below hold for every graph with the indicated exceptions to degree four, without any minimality assumption.

| Exceptional vertices | Lower bound on W |
|---|---|
| One of degree two | B + 7 + (n − 27)₊ + 3(n − 45)₊ |
| Two adjacent of degree three | B + 8 + 2(n − 36)₊ + 4(n − 48)₊ |

In the first row a direct count from the defect and its two neighbours gives a coefficient of two on the last term. To get three, take the neighbour with the larger radius-three ball. Compare the number of neighbours within range on the two ends of a path. Repeated visits limit how often this comparison can lose a unit. Those visits shrink the radius-three ball, which already contributes to the distance sum. See the proof note and the declarations Shells.cross, Shells.crossing, Shells.additional and Shells.one_far.

## Reproduce

Use Lean 4.33.1 in a [Mathlib checkout at 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) with its compiled dependencies. From the checkout, set CARBON to the absolute path of the parent carbon directory, then run the following. A fresh temporary directory keeps the compiled artifacts separate.

~~~sh
work=$(mktemp -d)
cp "$CARBON/CarbonFinite.lean" "$CARBON/radius-three/CarbonExtended.lean" "$work/"
lake env bash -ec '
    export LEAN_PATH="$1:$LEAN_PATH"
    ulimit -s 65536
    lean -j1 -DElab.async=false -DautoImplicit=false -R "$1" -o "$1/CarbonFinite.olean" "$1/CarbonFinite.lean"
    lean -j1 -DElab.async=false -DautoImplicit=false -R "$1" -o "$1/CarbonExtended.olean" "$1/CarbonExtended.lean"
' bash "$work"
cd "$CARBON/radius-three"
python3 verify.py | diff - comparisons.csv
~~~

The four final axiom reports in this module contain only propext, Classical.choice and Quot.sound. The graph definitions come from the project's exact statement. The generated routes are checked by kernel reduction. They imply sufficient upper bounds, without relying on the Python code. Independently, verify.py reconstructs the graph and all shortest paths from every table, checks every first hop, and compares with the supplied adjacency lists. The CSV lists lower bounds for the two profiles, even when a particular bound is insufficient to exclude a profile.

## Attribution

The graph statement is by @vmancier. The clique and deficit lemmas are adapted from [@mrjohnson27's reduction](https://github.com/lefttosolve2/open-math-agents/pull/363827). The earlier comparison proof was submitted in [PR 371204](https://github.com/lefttosolve2/open-math-agents/pull/371204). The [three project files for the stronger bounds](https://github.com/bigdog69-lab/open-math-agents/commit/36f3578ce2f117ae06239cb414920f405df2a542) use the project imports and submission names. Here we rename the two solutions and combine them with our [previous deficit-four theorem](../CarbonFinite.lean).

Orders 37 to 41 use graph data from Mark V. Prizmic. Orders 46, 47 and 49 use [Ke's comparison graphs](https://github.com/aaddbda/kst-4reg-wiener-frontier-lean/blob/e28ef2bd28eae033fca37d1bf8463b4e582af116/receipts/kst_hits_45_60.json). For attribution and the original file digest see [NOTICE](NOTICE). No optimality claim is made for these graphs.

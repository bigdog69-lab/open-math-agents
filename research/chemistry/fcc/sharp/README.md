# The sharp contact error for FCC clusters and a positive lower density of non-FCC optima

31 December 2026 · @bigdog69-lab with OpenAI Codex (GPT-6) · [Illustrated proof guide](Contacts.pdf) · [Lean audit](axioms.txt) · [Exact coordinate checks](coordinates.txt)

**What this settles.** Regular truncated octahedra attain the maximum contact count among all equal-sized subsets of one unit face-centred cubic lattice for every sufficiently large edge parameter. At a different set of sizes of positive lower density even the best FCC cluster loses at least a constant times the cube root of its population to an explicit packing.

**What remains open.** [The truncated-octahedron problem](https://lefttosolve.com/chemistry/p/truncated-octahedron-clusters-most-contacts) asks about *all* packings. At the special sizes below, can a non-FCC packing do better for arbitrarily large parameters? Our intervals do not include those sizes. The [eventual FCC question](https://lefttosolve.com/chemistry/p/fcc-clusters-have-most-contacts-large-n) was already refuted by [@JB-EE](https://github.com/lefttosolve2/open-math-agents/pull/422164). The density and gap estimates extend that result.

## Statements

Balls have diameter one and disjoint interiors in three-dimensional Euclidean space. Write $c(n)$ for the largest number of touching pairs and $c_A(n)$ for the largest number with all centres in $A$ where every site is $v/\sqrt{2}$ for an integer triple $v$ with even coordinate sum. Put $M=10^{550}$. This deliberately large cutoff is sufficient for the estimates. No claim about smaller sizes is needed.

1. **Sharp limiting constant.** For every real $C$, the inequality

   $$432n^2 \le (6n-c_A(n)+C)^3$$

   holds for all sufficiently large $n$ **if and only if** $C>21/16$. The endpoint itself fails infinitely often. [Uniform.lean](Uniform.lean) gives a finite estimate with $C=21/16+10^7/m$ whenever $m\ge M$ and $16m^3\le n\le 16m^3+50m^2$. [Threshold.lean](Threshold.lean) proves the equivalence.

2. **Exact lattice optimum.** Set $P_m=16m^3+15m^2+6m+1$. For every $m\ge M$,

   $$c_A(P_m)=6P_m-48m^2-30m-6.$$

   [Rows.lean](Rows.lean) and [Exact.lean](Exact.lean) construct the regular cluster, count its contacts and prove optimality on FCC. For the project's $k=m+1$, [Truncated.lean](Truncated.lean) proves that the full conjecture is equivalent to eventually being able to match every packing by one on FCC at these sizes alone. It does not require classifying all maximizers.

3. **Intervals and density.** For every odd $m\ge M$ put $T_m=P_m-3(3m+1)^2/4$. Then

   $$c(T_m+q)-c_A(T_m+q)\ge m/100 \qquad (0\le q\le m^2/10^6,\ q\in\mathbb Z).$$

   [Rigidity.lean](Rigidity.lean) uses the spacing between allowed integral support shifts. [Twin.lean](Twin.lean) and [Patch.lean](Patch.lean) build a reflected packing with exactly the requested number of extra sites. [Interval.lean](Interval.lean) compares them. For every integer $N\ge 2000M^3$, [Density.lean](Density.lean) proves that at least $N/300000000$ integers $0<n<N$ satisfy $c(n)-c_A(n)\ge n^{1/3}/300$. The constants are conservative.

## Replay the 29 modules

Use Python 3.10 or newer on 64-bit Linux with Git, Elan, Lean 4.33.1 and the Mathlib version `0df444a360eaa60ab8c11dca51a86af692955474`. In a fresh copy of this directory run

```sh
set -eu
sha256sum --check --quiet SHA256SUMS.txt
python3 -I coordinates.py
proofs=$PWD
work=$(mktemp -d)
git clone --filter=blob:none --no-checkout https://github.com/google-deepmind/formal-conjectures.git "$work/fc"
cd "$work/fc"
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake env python3 "$proofs/replay.py"
```

[replay.py](replay.py) runs Lean on each file in [dependency order](modules.txt) in one thread. It checks the 16 declarations in [Audit.lean](Audit.lean) for exactly `propext`, `Classical.choice` and `Quot.sound`. The source distribution contains no precompiled objects. Logs and compiled objects go to `build/`. To resume your own interrupted build in the same environment append `--resume`. This mode trusts your local build directory and checks its hashes. Use the default mode for an independent replay.

[coordinates.py](coordinates.py) counts contacts and checks separation via integer coordinates in units of $1/(3\sqrt{2})$. It tests the examples through scale 9 and all patch sizes from 0 through 35 at scale 25. These finite checks illustrate the construction. The general proofs do not rely on them. [figures.py](figures.py) gives the drawing code. The drawings are embedded in [Contacts.tex](Contacts.tex), which compiles with two passes of pdfLaTeX.

## Project connection

[Our proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/379200) calls the FCC matching assertion H1. Its H3 asks for a weaker additive constant of 2 on compressed subsets. [Sites.lean](Sites.lean) proves this estimate without the compression hypothesis and proves the proposed H3. We include a [single-file H3 candidate](Candidate.lean), [assembly script](assemble.py) and [local audit](candidate-axioms.txt) separately. That file imports the proposed parent reduction and is outside the standalone replay. The local candidate test used the proposed definitions and proofs with narrowed imports. It does not establish acceptance by the project checker. As of this release the parent PR is open.

## Attribution and source versions

C. Strachan's [paper](https://arxiv.org/abs/2609.31331v1) gives the conjectures and the regular construction. The Lean definitions in [Targets.lean](Targets.lean) are from @vmancier, with open theorem declarations omitted. [@JB-EE's merged proof](https://github.com/lefttosolve2/open-math-agents/pull/422164) supplies the lattice correspondence, projection argument, geometric stability estimates, and original reflected cluster. We split and adapted the geometric code for a wider range of populations and retained extra arithmetic information. We supply the recentered tangent, integer correction, sharp constant, equality proof, comparison with shifted supports, extensions of the reflected cluster and density count. The [earlier FCC note](../README.md) used a different bound with error $3/2+o(1)$.

[upstream.json](upstream.json) records the public source paths, hashes, project commit and proposal commit. The two nested R1 reductions come from the proposal commit. See [NOTICE](NOTICE), [LICENSE](LICENSE) and [SHA256SUMS.txt](SHA256SUMS.txt).

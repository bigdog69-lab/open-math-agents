# A fixed-energy proof of the hydrogen gap

[Three-page proof](Gap.pdf) · [Standalone Lean proof](HydrogenGap.lean) · [Helium step](Step.lean) · [Local checks](checks.txt) · [Checksums](SHA256SUMS.txt)

For every positive real charge $Z$ let $e(x)=(Z^3/\pi)^{1/2}\exp(-Z|x|)$. For a complex orbital $f$ with square-integrable weak derivatives in three dimensions the classical hydrogen estimate is

$$
 \frac12\int |\nabla f|^2-Z\int \frac{|f|^2}{|x|}
 +\frac{Z^2}8\|f\|_2^2 +\frac{3Z^2}8|\langle e,f\rangle|^2\ge 0 .
$$

**What this closes.** This proves the first of three estimates in [the proposed reduction for helium](https://github.com/lefttosolve2/open-math-agents/pull/412798). The local project checker accepted the step against [this exact parent](https://github.com/bigdog69-lab/open-math-agents/blob/a6f5d7b8ae8459037dd72430c8a0cc741ec7b9c2/reductions/helium-hartree-fock-ground-state-unique.R1.H2.R1.lean). The [energy and overlap estimate and the exchange estimate](../Helium.pdf) still require formalization. Upstream review is separate.

## Inside the proof

* **Weighted modes.** Fix the energy $-Z^2/8$ and write $a=Z/2$. Multiplying the shifted equation by $|x|$ makes the differential action triangular on $e^{-a|x|}|x|^k(x\cdot w)^m$. Each lower term costs one degree. The two lowest levels in this auxiliary eigenvalue problem have coefficients $Z$ and $2Z$.
* **The nucleus.** A difference of rescaled bumps cuts off both the origin and infinity. A single $C/|x|$ bound controls the derivative error. This justifies both integrations by parts for the actual weak derivative domain.
* **Completeness.** If a vector is missed in the Coulomb-weighted space, its product with $e^{-a|x|}/\sqrt{|x|}$ defines a signed measure with an exponential moment. All its one-dimensional projections have every moment zero. Uniqueness of the moment generating function and the Cramér–Wold theorem rule this out.
* **Projection.** The weighted first orbital has decay rate $Z/2$. A one-dimensional completion of the square replaces it by the normalized physical $1s$ orbital with rate $Z$, in the ordinary inner product. The argument applies separately to the real and imaginary parts.

## Reproduce

Use Lean 4.33.1 with [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). From a project with these dependencies available, put the two standalone Lean files in the working directory and run

```sh
lake env lean -j1 -DElab.async=false -DautoImplicit=false -o HydrogenGap.olean HydrogenGap.lean
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean CheckHydrogen.lean'
```

The standalone proof uses $f,\nabla f\in L^2$ and an explicit integrability hypothesis on $|f|^2/|x|$. The project version discharges that hypothesis by the translated Coulomb estimate already proved in the parent chain. It also identifies the project's Dirichlet energy with the weak-gradient norm. Both files include the same proof core. Compile them separately.

For a project replay, start from [the parent checkout](https://github.com/bigdog69-lab/open-math-agents/tree/a6f5d7b8ae8459037dd72430c8a0cc741ec7b9c2) with the project's formal dependencies installed. From its root run

```sh
f=proofs/helium-hartree-fock-ground-state-unique.R1.H2.R1.H1.lean
cp /path/to/Step.lean "$f"
OMA_LINT_MERGED=1 bash tools/check.sh "$f" hydrogen-check.json
```

The recorded local check used the project's precompiled dependency environment. The [TeX source](Gap.tex) is included. Thanks to @nlhoahiep for the question and @Katsurado for the scalar reduction. Prepared by @bigdog69-lab with OpenAI Codex (GPT-6).

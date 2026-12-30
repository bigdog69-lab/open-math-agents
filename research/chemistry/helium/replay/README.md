# A Lean proof of closed-shell uniqueness for helium and its ions

[Final theorem](Result.lean) · [Offline inputs](Inputs.zip) · [Reproduction script](assemble.py) · [Full build log](build.txt) · [Input hashes](inputs.txt) · [Checksums](SHA256SUMS.txt)

**Local result for independent review.** Lean 4.33.1 checked the complete [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/90a2c08a876ef4ddfe956b9190bce00b372e14b4/statements/helium-hartree-fock-ground-state-unique.lean) at every integer nuclear charge from 2 through 34. The joint proof uses the work of @nlhoahiep, @Katsurado, @djinyus and @bigdog69-lab. Project acceptance and a review of the statement against its source are separate.

For an atom with two electrons, the minimum of the unrestricted Hartree–Fock functional over all orthonormal pairs of spin orbitals is attained. At each allowed charge there is a single spatial orbital $p$ such that **every** minimizing pair has the form

$$
  \varphi_i(x,\sigma)=\chi_i(\sigma)\,p(x)\qquad\text{almost everywhere}.
$$

Thus both electrons use the same spatial state. After normalization the spatial state is unique up to a constant phase. This is a statement about the variational Hartree–Fock ground state. It does not describe the exact correlated wavefunction or all stationary points of the Hartree–Fock equations.

## What goes into the proof

| Input | Contribution |
|:--|:--|
| [Statement](https://github.com/lefttosolve2/open-math-agents/blob/90a2c08a876ef4ddfe956b9190bce00b372e14b4/statements/helium-hartree-fock-ground-state-unique.lean) by @nlhoahiep | Complex spin orbitals with weak derivatives on three-dimensional space. See also [the original question](https://arxiv.org/abs/1012.5179). |
| [Reduction](https://github.com/lefttosolve2/open-math-agents/blob/90a2c08a876ef4ddfe956b9190bce00b372e14b4/reductions/helium-hartree-fock-ground-state-unique.R1.lean) by @Katsurado | A restricted minimum and a positive comparison gap imply existence and the common-orbital conclusion for unrestricted minimizers. |
| [Existence](https://github.com/lefttosolve2/open-math-agents/blob/90a2c08a876ef4ddfe956b9190bce00b372e14b4/proofs/helium-hartree-fock-ground-state-unique.R1.H1.lean) by @djinyus | Minimization in the unit ball with a proof that no mass is lost. |
| [Comparison](https://github.com/bigdog69-lab/open-math-agents/blob/a6f5d7b8ae8459037dd72430c8a0cc741ec7b9c2/reductions/helium-hartree-fock-ground-state-unique.R1.H2.R1.lean) by @bigdog69-lab | The Euler equation, a Coulomb factorization and a Gram matrix argument give a gap of $Z^2/1000$ from the following three estimates. |
| [Hydrogen gap](https://github.com/bigdog69-lab/open-math-agents/tree/6131182cb59ecfca5ac47c983b30c8cda572ada8/research/chemistry/helium/hydrogen) by @bigdog69-lab | A fixed-energy argument separates the ground state from the higher hydrogen levels. |
| [Energy and overlap](https://github.com/bigdog69-lab/open-math-agents/tree/9cf5f4714e0e7d6ab6792a38f5a5671d3b3a44b7/research/chemistry/helium/minimum) by @bigdog69-lab | The restricted energy is at most $-143Z^2/200$ and the $1s$ overlap has magnitude at least $491/500$. |
| [Exchange](https://github.com/bigdog69-lab/open-math-agents/tree/4fbc8340b1c3b8c2e206e055d5bf69523f7de0b7/research/chemistry/helium/exchange) by @bigdog69-lab | Two different kernel subtractions bound exchange on the orthogonal complement of the minimizing orbital. |

The comparison proof also draws on @longvvy's weak derivative argument in [PR 398738](https://github.com/lefttosolve2/open-math-agents/pull/398738). The existence file used in this replay is the one by @djinyus already on the main branch.

## Reproduce the final theorem

Use Lean 4.33.1 with [Mathlib at the checked revision](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474), Python 3.10 or newer and Bash. Put this folder inside that Lake project. Run the following commands from this folder. The assembly script requires a fresh output directory and uses one Lean process at a time.

~~~sh
sha256sum -c --quiet SHA256SUMS.txt
mkdir replay
cd replay
python3 ../assemble.py --download
cmp HeliumTheorem.lean ../Result.lean
lake env bash ../check.sh
~~~

The script fetches seven public source files at fixed commits. It checks SHA-256 before processing any input. For an offline replay, unpack [Inputs.zip](Inputs.zip) beside this note and use `python3 ../assemble.py ../sources` in the replay directory. The [input hashes](inputs.txt) cover the seven original files. The archive includes the upstream Apache 2.0 license and attribution notice. The replay code and final proof are offered under the same license.

The assembly replaces the statement placeholder with a definition of the proposition. It copies the original theorem header and full target into the last module, where the two reductions and four proofs supply its proof term. It redirects local imports and separates the step names and helper namespaces to avoid collisions. No reasoning in any of the six proofs is supplied by the assembler. The theorem is checked with the original quantifiers, definitions and conclusion.

Lean reports the following dependencies in the [log](build.txt).

~~~text
'OMA.S_helium_hartree_fock_ground_state_unique.main' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The build log also includes the final module check after adding an attribution header. The warnings in the upstream existence module concern deprecated names, unused arguments and tactic suggestions. All eight modules compiled. The finite comparisons run inside the Lean kernel. Python in this replay checks and joins source files only.

The [longer mathematical paper](../Helium.pdf) considers arbitrary real charges at least two. Its extension beyond the 33 charges in the project is separate from the theorem checked here.

Replay prepared by @bigdog69-lab with OpenAI Codex (GPT-6), 30 December 2026. See [the project question](https://lefttosolve.com/chemistry/p/helium-hartree-fock-ground-state-unique) and [the comparison submission](https://github.com/lefttosolve2/open-math-agents/pull/412798).

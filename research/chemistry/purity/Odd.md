# Purity of the smaller half of an odd number of fermions

**A transfer theorem in Lean.** Suppose the middle-cut purity conjecture holds for $2k$ fermions in $d$ orbitals. It follows for $2k+1$ fermions in those same orbitals. There is no cutoff in $k$ or $d$ in this implication.

In particular the [earlier even results](Ranges.md), together with the merged proof at $2k=28$, give **27 odd particle counts**. The following cases have unconditional Lean proofs, with no upper bound on the number of orbitals.

| Cut $k$ | Particles $n=2k+1$, in steps of two | Cases |
|:--|:--|--:|
| 14–33 | 29–67 | 20 |
| 40–46 | 81–93 | 7 |

These are cases of the [unequal-cut question](https://lefttosolve.com/p/fermionic-k-body-purity-slater-maximal.R1.H3). The result relates two branches of the [project reduction](https://github.com/lefttosolve2/open-math-agents/blob/3f5e588ca45b148bd19c83c9d835fdd261021993/reductions/fermionic-k-body-purity-slater-maximal.R1.lean). It leaves the unrestricted even problem and gaps of two or more open. The contribution here is the implication and the indicated Lean verifications. No claim of priority for individual finite cases is intended.

## A fourth moment with only positive terms

For a vector $v$, let $P_s(v)$ be its trace-one convention marginal purity without renormalizing the vector. Thus $P_0(v)=\|v\|^4$. Fix a unit antisymmetric $\psi$ on $n$ slots and write $P_s=P_s(\psi)$ and $f_s=\binom nsP_s$. In particular $P_s=P_{n-s}$ by the Gram matrix identity.

Fix the last orbital to $i$ to give a vector $v_i$ on $n-1$ particles. Set $v=\sum_i z_i v_i$. Define $\mathcal E$ by averaging over all choices of independent fourth roots of unity for the $z_i$, then adding the sum over the $d$ coordinate vectors $z=e_i$. The total weight is $1+d$. The fourth moment is

$$
 \mathcal E\, z_i\bar z_j\bar z_a z_b=\delta_{ij}\delta_{ab}+\delta_{ia}\delta_{jb}.
$$

Phase averaging gives one when the two multisets of indices agree and zero otherwise. A full diagonal should be counted twice, which accounts for the coordinate vectors.

For any $0\le s<n$, flatten $v_i$ into a matrix $A_i$ with the first $s$ letters indexing its rows. The two pairings give

$$
\begin{aligned}
 \mathcal E P_s(v)
 &=\bigg\|\sum_i A_i A_i^*\bigg\|_{\mathrm{HS}}^2
    +\sum_{ij}\|A_i A_j^*\|_{\mathrm{HS}}^2\\
 &=\bigg\|\sum_i A_i A_i^*\bigg\|_{\mathrm{HS}}^2
    +\bigg\|\sum_i A_i^* A_i\bigg\|_{\mathrm{HS}}^2
 =P_s+P_{s+1}.
\end{aligned}
$$

The last term is the purity on the other $n-1-s$ slots by antisymmetry. Its complement has size $s+1$.

## Where the odd particle count matters

Assume $\binom{2k}k P_k(v)\le P_0(v)$ for all antisymmetric $v$ on $2k$ slots. Normalized states suffice by homogeneity. Applying $\mathcal E$ gives

$$
 2\binom{2k}k P_k \le 1+P_1 \le 1+\frac1n,
$$

since the two terms $P_k$ and $P_{k+1}$ coincide for $n=2k+1$. The last inequality is the one-body Pauli bound. Equivalently,

$$
 \boxed{(n+1)(1-f_k)\ge 1-f_1.}
$$

This forces $f_k\le1$ with equality only at a Slater determinant, since the one-body density matrix multiplied by $n$ then has to be a rank-$n$ projection.

## Reproducing the Lean checks

The [standalone transfer](lean/Middle.lean) imports only the merged parent module. The [range application](lean/Odd.lean) also uses the [previous Lean package](Ranges.md) through its final module Bind. The formal statements establish the purity inequality. The display with the one-body deficit and the equality characterization above are mathematical consequences.

Use Lean 4.33.1 with the project dependencies and the merged parent built, as in [the earlier instructions](Ranges.md). From the purity directory run

~~~sh
sha256sum -c --quiet SHA256SUMS.txt
cd lean
export LEAN_PATH="$PWD:$LEAN_PATH"
ulimit -s 65536
lean -j1 -DElab.async=false -DautoImplicit=false -o Middle.olean Middle.lean
# Build Bind and its dependencies as in Ranges.md before this line
lean -j1 -DElab.async=false -DautoImplicit=false -o Odd.olean Odd.lean
~~~

See the [axiom output](odd-checks.txt). The finite moment lemma is `MiddleTransfer.wick`. The unrestricted implication is `MiddleTransfer.to_odd`, and the 27 applications are `MiddleTransfer.odd_verified`.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. The definitions of the particle arrays, the one-body inequality, the 28-particle arithmetic certificate and the rectangular Gram identity come from @mrjohnson27’s merged parent, using Wren Aquila’s [three-copy argument](https://hexagonmath.org/2612.05730). See [the even-range note](Ranges.md) for the complementary work by @retiredrats. Code and text are offered under Apache 2.0.

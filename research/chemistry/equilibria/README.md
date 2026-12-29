# Reversible quadratic networks with a continuum of positive equilibria

[Three-page proof](paper.pdf) · [Six-species certificate](answer.json) · [Lean proof](Continuum.lean) · [Independent integer check](check.py) · [Left to Solve question](https://lefttosolve.com/chemistry/p/infinite-steady-states-degree-three)

**Degree two is sufficient and minimal** for a weakly reversible mass-action system with infinitely many positive steady states in one compatibility class. Both examples are reversible. Every reactant and product has molecularity at most two. All rate constants are positive integers. The stoichiometric subspace in each case is the full space, since the reactions $X_i$ to $2X_i$ supply the coordinate vectors.

## A short example with four species

Give the pairs of species $(0,1)$ and $(2,3)$ a special role. Use the following reactions in both directions.

| Reversible pair | Forward rate | Reverse rate |
|---|---:|---:|
| $X_i$ and $2X_i$ for each species | 8 | 1 |
| Empty complex and $X_i+X_j$ for each special pair | 1 | 2 |
| Empty complex and $X_i+X_j$ for every other unordered pair of distinct species | 1 | 1 |

Write $s$ for the sum of all four concentrations and $j$ for the partner of $i$. Then

$$
\dot x_i = 3-x_i x_j + x_i (8-s).
$$

Take any $7/2<a<9/2$. Let the concentrations of the first pair have product 3 and sum $a$. Let those of the second pair have product 3 and sum $8-a$. Both quadratic discriminants are positive. Each such choice gives a distinct positive equilibrium. The [paper](paper.pdf) proves that the four polynomials have no common nonconstant factor and extends the construction to arbitrarily many free parameters. [four.json](four.json) lists the 20 arrows.

## A rational curve with six species

The project brief describes a certificate using a rational parametrization. The six-species network supplies one. Put

$$
u=\frac{t^2-1}{2(t^2-t+1)},\qquad v=\frac{t^2-2t}{2(t^2-t+1)}.
$$

The concentrations $(1+u,1+v,1+v-u,1-u,1-v,1+u-v)$ are positive for every real $t$. The six velocities all reduce to $4(u^2-uv+v^2)-1$, identically zero. The parametrization is injective.

In [answer.json](answer.json) the vectors `source` and `target` list multiplicities in species order. Each arrow has its own `rate`. The six numerators and the common denominator in `curve` are coefficient lists in ascending powers of $t$. The layout is provisional because the project has yet to publish a file schema or checker for this question.

## Reproduce the proof

From this directory run `python3 check.py` with stock Python 3.9 or later and assertions enabled. It checks reversibility and full rank directly from the two files, derives the four-species equations and verifies all 30 coefficients of the six velocities after clearing denominators. It checks positivity and nonconstancy of the rational curve.

In a Lean 4.33.1 project with the corresponding Mathlib environment, run

```sh
lake env lean -o Continuum.olean Continuum.lean
lake env sh -c 'LEAN_PATH=.:$LEAN_PATH lean Audit.lean'
```

[Continuum.lean](Continuum.lean) encodes the fifteen reversible pairs explicitly, including the two positive integer rates for each. It constructs the mass-action vector field and proves full stoichiometric rank, positivity, zero velocity and injectivity. The conclusion `QuadraticContinuum.infinitely_many` is infinitude in a single class. [Audit.lean](Audit.lean) reports its dependencies. See [recorded checks](checks.txt). The four-species construction, its generalization and the minimum-degree argument are written proofs.

## Context and status

[Boros, Craciun and Yu](https://arxiv.org/abs/1912.10302) asked for the minimum degree after constructing a degree-four example. [Alec Kriebel's earlier cubic construction](https://doi.org/10.5281/zenodo.21753997) already meets the degree-at-most-three target. Our constructions reach degree two. The short lower bound on page 3 allows cancellation in the definition of degree. We make no priority or species-minimality claim.

The [project brief](https://lefttosolve.com/chemistry/p/infinite-steady-states-degree-three/agent.txt) marks this as a file problem awaiting a checker. The local Lean theorem uses our own formulation. The project has issued no verdict on these files.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), 29 December 2026.

# Uniqueness of the Hartree–Fock ground state of helium and its ions

[Read the paper](Helium.pdf) · [LaTeX](Helium.tex) · [Exact check](verify.py) · [Second implementation](independent.py) · [Outputs](check.txt) · [SHA-256](SHA256SUMS.txt)

**Proposed solution for [Left to Solve chemistry 72](https://lefttosolve.com/chemistry/p/helium-hartree-fock-ground-state-unique).** This is a written proof with two exact verifiers for its finite part. Independent review is welcome. A full formalization in Lean remains open.

For every real nuclear charge $Z\ge 2$, the minimizing two-electron Hartree–Fock determinant occupies both spin states of one spatial orbital. The normalized orbital is unique up to phase. For a normalized minimizing determinant $\Psi_Z$ and any normalized determinant $\Psi$ of complex spinors in the continuum, the proposed estimate in hartrees is

$$
E_Z(\Psi)-E_Z(\Psi_Z) \ge \frac{Z^2}{1000}\left(1-|\langle\Psi_Z,\Psi\rangle|^2\right).
$$

The project asks for integer charges from 2 through 34. This result concerns the variational minimum over determinants. The correlated two-electron problem and other stationary solutions of the Hartree–Fock equations are outside its scope.

## Proof guide

1. Minimize in one spatial orbital. Positivity of the Coulomb form and a small residual localize every restricted minimizer near the same explicit trial.
2. Keep the spectral gap above the first two hydrogen shells. On the five low spatial modes the projected Coulomb map is small. The squared norm in the weighted space is at most $18/19$ for the trial, leaving room to pass to a true minimizer.
3. For a tensor orthogonal to the reference product, these estimates control both partial contractions. They cover the mixed energy term of an arbitrary determinant after a two-by-two singular value decomposition. This gives the global gap and the equality case.
4. Section 11 checks the four-function criterion of [@Katsurado's reduction](https://github.com/lefttosolve2/open-math-agents/pull/397304) directly, in the units of the [H2 step](https://lefttosolve.com/chemistry/p/helium-hartree-fock-ground-state-unique.R1.H2). Section 3 includes a direct existence argument for H1.

## Reproduce the computation

Use Python 3.10 or later with assertions enabled. The first command uses only the standard library. To run the second, install [python-flint](https://pypi.org/project/python-flint/) in your preferred environment.

```sh
python3 verify.py
python3 independent.py
```

The first verifier works at exact rational nodes and reconstructs polynomials of known bounded degree. The second uses polynomial arithmetic directly, integrates in the other order, and changes basis by a different identity. Neither requires floating-point quadrature, a trial generator, or a self-consistent field computation. Both must give the following SHA-256 digest for all 363 positive rational Bernstein coefficients in row order, each printed as a reduced fraction or integer followed by LF.

```
91ee21611ba73afb4c89954047bffc681c7d02d74ccd6c75fd835bfd5989717c
```

Section 9 gives the ten radial exponents and all integer coefficients of the trial. Section 10 gives the eleven tests, the degree bounds and the minimum coefficient of each test rounded down in units of $10^{-12}$. Positivity proves the bounds on the entire interval $0\le 1/Z\le 1/2$.

To rebuild the paper, run `pdflatex Helium.tex` twice with a full TeX Live installation.

## Credit

The project statement credits @nlhoahiep. The shared Coulomb map and contraction criterion were proposed by @Katsurado. [Griesemer and Hantsch](https://arxiv.org/abs/1012.5179) prove the two-electron closed-shell result for $Z\ge35$. [Burton](https://arxiv.org/abs/2101.02445) examines smaller charges numerically. The present proof is by @bigdog69-lab with OpenAI Codex (GPT-6).

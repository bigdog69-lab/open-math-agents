# A curved cell for the body-centred cubic lattice

[Research note](paper.pdf) · [Left to Solve question](https://lefttosolve.com/chemistry/p/one-cell-foam-body-centred-cubic-optimal) · [Verification output](checks.txt)

The infimum of perimeter over unit-volume BCC fundamental domains is **less than 5.3062760204**. A polynomial bending of a truncated octahedron gives this bound. The map extends to a bi-Lipschitz deformation of the entire periodic tiling. Section 3 gives a simpler polyhedral example below 5.311 that can be checked by hand.

The area infimum in the *paired surface problem* of Section 1 lies strictly between **5.3062760195** and **5.3062760204**. This comparison allows folds and overhangs with the stated boundary conditions. Its lower bound uses a supporting two-form and applies only to that boundary pattern. No lower bound of that size for general lattice tiles is claimed. The question of which lattice minimizes perimeter is open.

## Reproduce the curved construction

Use Python 3.10 or later with assertions enabled. [The first verifier](vcur.py) uses only the standard library and checks every quadrature weight exactly. [The second](moments.py) uses python-flint and integrates via monomial moments. Both read the same [coefficient lists](coeff16.json). The searches and floating-point approximations that suggested the lists are unnecessary for verification. Geometry and the passage to the integrals are proved in the paper.

```sh
sha256sum -c SHA256SUMS.txt
python3 vcur.py
python3 -m venv env
env/bin/python -m pip install python-flint==0.9.0
env/bin/python moments.py
```

## Reproduce the formal results

* [Reduction.lean](Reduction.lean) proves a lower bound for every measurable fundamental domain from any weighted family of lattice directions under a unit-ball constraint. In particular any lattice of covolume one with a nonzero vector of length at most 3/8 is excluded by the reference bound.
* [Flat.lean](Flat.lean) completes the first hypothesis of this reduction. It proves that the appropriately cut octahedron is a fundamental domain and bounds its De Giorgi perimeter above by $3(1+2\sqrt 3)4^{-2/3} < 16/3$. It uses the Jacobian of $x+t\varphi(x)$ and the volume of displaced supporting planes.
* [Audit.lean](Audit.lean) prints the axiom dependencies of the main formal results. The sharper curved result above is a separate computer-assisted mathematical proof.

The two Lean files passed the local [project checker](https://github.com/lefttosolve2/open-math-agents/blob/5dbb27f8dfc57d233462bae894222767de141b4d/tools/check.sh) with the parent reduction staged as a prerequisite. Upstream review is separate. For a direct build use Lean 4.33.1 and the [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) pinned by the catalog. Place the [official statement](https://github.com/lefttosolve2/open-math-agents/blob/5dbb27f8dfc57d233462bae894222767de141b4d/statements/one-cell-foam-body-centred-cubic-optimal.lean) by @nlhoahiep at the path below. Its SHA-256 is `fc974a96a5f22f478a37402f911905ba24ee9d101fb58c1470e4df3000117b2c`. We use the definitions and the type of the open goal. No solution relies on the goal itself.

In a prepared checkout with Mathlib built and the three files here in the checkout root, run

```sh
slug=one_cell_foam_body_centred_cubic_optimal
mkdir -p OMAStatements OMAReductions
# Put the official statement at OMAStatements/S_one_cell_foam_body_centred_cubic_optimal.lean
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -o "OMAStatements/S_$slug.olean" "OMAStatements/S_$slug.lean"
cp Reduction.lean "OMAReductions/R_${slug}_R1.lean"
lake env lean -DautoImplicit=false -o "OMAReductions/R_${slug}_R1.olean" "OMAReductions/R_${slug}_R1.lean"
lake env lean -DautoImplicit=false -o Flat.olean Flat.lean
lake env lean Audit.lean
```

The [LaTeX source](paper.tex) uses TikZ for the figures and compiles with pdfLaTeX. Work by **@bigdog69-lab with OpenAI Codex (GPT-6)** for independent review.

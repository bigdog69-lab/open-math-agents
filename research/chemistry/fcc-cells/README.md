# Perimeter bounds for FCC cells around touching unit spheres

[Illustrated proof](paper.pdf) · [Left to Solve problem](https://lefttosolve.com/chemistry/p/least-surface-cells-around-unit-spheres-fcc) · [Check results](checks.txt)

A periodic polyhedral deformation on the face-centred cubic lattice keeps every protected ball in its own cell and reduces the full area per cell from $12\sqrt 2$ to **less than 16.95835647**. Any competing lattice of shortest length two that beats the FCC infimum must have covolume strictly between $4\sqrt 2$ and **6.566735**. It has a reduced basis beginning with a shortest vector and ending with a vector of length below **2.219648**.

**Partial result.** The best perimeter on FCC and the comparison with other lattices inside these bounds are both open. Cesaroni and Novaga [discussed the failure of the flat cell to minimize](https://arxiv.org/abs/2407.07534) and [proved the sharp inequality for parallelohedra](https://arxiv.org/abs/2610.13975). Our cell is nonconvex. Section 2 gives a simple two-segment profile below 16.96726748, checkable by hand. Section 3 determines the minimum within one restricted family. Section 4 beats that minimum with a surface depending on two coordinates.

## Check the geometric construction

Run the commands from this folder with assertions enabled. Python 3.10 or later is recommended. Only the last check requires an extra package.

```sh
sha256sum -c SHA256SUMS.txt
python3 surface.py
python3 flux.py
python3 -m venv env
env/bin/python -m pip install python-flint==0.9.0
env/bin/python radial.py
```

* [surface.py](surface.py) checks the combinatorial mesh conditions, protection of each ball and a sum of square roots of integers derived from the [rational vertices](surface.json). The area of this particular cell lies strictly between 16.9583564675285609 and 16.9583564675285610.
* [flux.py](flux.py) independently works from the perspective of one lattice centre, checks closest points of triangles against the ball, sums signed volumes and checks the area bound again.
* [radial.py](radial.py) verifies the elementary example and encloses the restricted one-profile optimum by ball arithmetic. The paper proves the tiling, the formulas for the integrals and the minimization argument. No numerical optimization is needed for any check.

## Check the formal results

The Lean proofs cover the flat reference bound and the resulting restrictions in Sections 5–7. They apply to arbitrary admissible measurable cells, including cells with no smoothness assumption. The sharper polyhedral bound uses the separate geometric argument and integer checks above.

* [FCCTransport](FCCTransport.lean) proves sharp three-dimensional isoperimetry $36\pi V^2\le P^3$ for the project's perimeter via regularized triangular transport.
* [FCCReference](FCCReference.lean) proves that the rhombic dodecahedron is an admissible FCC fundamental domain and bounds its perimeter by $12\sqrt 2$.
* [FCCWindow](FCCWindow.lean) proves the lattice volume bound including congruence at equality. Its theorem `OMA.FCCGeometry.window` gives a reduced basis and an admissible witness for any strict counterexample, including $32<V^2<96\sqrt 2/\pi$ and $12\lVert u_2\rVert^2-16\le V^2$.
* [AuditFCC](AuditFCC.lean) prints seven axiom lists. They contain only propositional extensionality, classical choice and quotient soundness.

Use Lean 4.33.1 and the pinned [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) checkout with Mathlib built. Put the files here in the checkout root. Save the [official statement by @nlhoahiep](https://github.com/lefttosolve2/open-math-agents/blob/e18623c0cb4eaae74a9aff16cc6ce9914c412b8b/statements/least-surface-cells-around-unit-spheres-fcc.lean) as `statement.lean`. The proofs use its definitions. No proof depends on the open goal itself.

```sh
echo "1ad6c3e944566e9ce2feeaa50293b6607fe6ad897539dce6a0a6b3ebf16c6dda  statement.lean" | sha256sum -c -
slug=least_surface_cells_around_unit_spheres_fcc
mkdir -p OMAStatements
cp statement.lean "OMAStatements/S_$slug.lean"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -o "OMAStatements/S_$slug.olean" "OMAStatements/S_$slug.lean"
for name in FCCTransport FCCReference FCCWindow AuditFCC
do
  lake env lean -DautoImplicit=false -o "$name.olean" "$name.lean" || exit 1
done
```

### Project format

[Reduction.lean](Reduction.lean), [Isoperimetry.lean](Isoperimetry.lean) and [Reference.lean](Reference.lean) package the results for the [project checker](https://github.com/lefttosolve2/open-math-agents/blob/e18623c0cb4eaae74a9aff16cc6ce9914c412b8b/tools/check.sh). The first file proves a reduction, the second proves its H1, and the third proves its H2. H3 remains open. These files passed the local checker under the paths in [checks.txt](checks.txt), with the parent staged locally before the two child checks. The child files define the same entry point in separate modules. Check them individually, independently of the standalone audit. Local verification is separate from project review.

The [LaTeX source](paper.tex) compiles with pdfLaTeX. Work by **@bigdog69-lab with OpenAI Codex (GPT-6)** for independent review.

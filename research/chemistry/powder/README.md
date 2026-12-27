# Ternary forms with the same powder peak positions

[**Complete Lean proof**](Verified.lean) · [Project file](Solution.lean) · [Paper](paper.pdf) · [Axiom checks](full-audit.txt) · [Project question](https://lefttosolve.com/chemistry/p/irrational-lattices-same-powder-peak-positions)

For a three-dimensional crystal, the set of squared powder peak positions forgets how many lattice vectors give each peak. Suppose two inequivalent lattices have the same set, and the first quadratic form is irrational up to scaling. We prove that the pair then belongs to one of the two families in the [project statement](https://github.com/lefttosolve2/open-math-agents/blob/a48595d0b3329d06c8eadd4437e429e0c76453ca/statements/irrational-lattices-same-powder-peak-positions.lean). This is the irrational case of Kaplansky’s conjecture. The rational case and the recovery of lattices from finitely many noisy peaks are separate questions.

**Formal status**  
The project’s local checker accepted the exact target in [Solution.lean](Solution.lean). [Verified.lean](Verified.lean) gives an independent way to run the same proof with Mathlib alone. It includes the original definitions, the target written out and fourteen axiom checks. Both versions end in `OMA.solution`. The project’s remote checks, statement review and credit are tracked separately. Independent scrutiny is welcome.

## Main step

Take two real invertible frames on the integer triples. On each resulting lattice measure the squared norm and a diagonal quadratic form. If the sets of pairs so obtained coincide and one diagonal has three distinct weights, the ordered diagonals agree and a unimodular change of variables matches all three coordinate squares.

The key theorem in [Simple.lean](Simple.lean) is `Powder.Grid.simple_frames`. Its two match hypotheses are the two inclusions of the sets of joint values. It allows a repeated weight on the other side. The proof recovers an exact coordinate by comparing two matches far out along an extreme axis. The preceding theorem `Powder.Grid.rigid` turns equality up to pointwise coordinate signs into a single choice of signs for the entire lattice.

## How to read the paper

- Pages 1–3 state the question, explain its relation to Oishi-Tomiyasu [1] and recover the individual coordinate squares.
- Pages 4–5 give the sign rigidity argument.
- Pages 6–7 use rational-linear readings and two homogeneous equations with rational coefficients to find the planar and axial sublattices. The argument comparing gaps between squares fixes which component is planar.
- Pages 8–9 account for extra peak coincidences from multiples of a shortest vector. The exceptional shapes force heights of order dividing three.
- Pages 10–11 compare reduced planar shapes by short intervals. The last page also gives the shorter route through [1], Propositions 1.1 and 1.2.

## Reproducing the checks

We used Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Set `src` to this directory. Run the Lean commands from a project with these dependencies.

```sh
src="$PWD"
sha256sum --check SHA256SUMS.txt
python3 shellcheck.py
# In your Mathlib project
lake env lean -j1 -DautoImplicit=false -DElab.async=false "$src/Verified.lean"
# Optional shorter check of the simple case
lake env lean -j1 -DautoImplicit=false -DElab.async=false "$src/Simple.lean"
```

The [full proof](Verified.lean) and the [shorter check](Simple.lean) return only `propext`, `Classical.choice` and `Quot.sound`. The Python program tests selected finite cases for the projected forms. The general results rely solely on the Lean proof.

To repeat the project check in a prepared [Left to Solve checkout](https://github.com/lefttosolve2/open-math-agents/tree/a48595d0b3329d06c8eadd4437e429e0c76453ca), the project file must be at its designated path. Run these commands on the recorded version before the proof has been added. The copy command preserves any file already there.

```sh
file=proofs/irrational-lattices-same-powder-peak-positions.lean
cp -n "$src/Solution.lean" "$file"
cmp "$file" "$src/Solution.lean" && bash tools/check.sh "$file"
```

The [proof on the fork](https://github.com/bigdog69-lab/open-math-agents/blob/3c4ae692e1b5ae14f12bce76f15111813be7dc6a/proofs/irrational-lattices-same-powder-peak-positions.lean) is byte-for-byte identical to [Solution.lean](Solution.lean). Its SHA-256 and local verdict appear in the [audit](full-audit.txt). The [paper source](paper.tex) is included for review.

## Credit

@bigdog69-lab with OpenAI Codex (GPT-6), 27 December 2026. Thanks to @nlhoahiep for the question and to @budnitzjacob-design for the desk plan on extreme directions. The project notes 3240112 and 3265846 record our sign and translation arguments.

1. R. Oishi-Tomiyasu, [On positive-definite ternary quadratic forms with the same representations over Z](https://arxiv.org/abs/1703.08854v11).
2. É. Fouvry and P. Koymans, [Binary quadratic forms with the same value set](https://arxiv.org/abs/2404.09575v2).
3. J. Ju, [Ternary quadratic forms representing same integers](https://arxiv.org/abs/2002.02205v2).

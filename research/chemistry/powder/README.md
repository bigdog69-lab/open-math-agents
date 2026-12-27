# Ternary forms with the same powder peak positions

[**Paper for review**](paper.pdf) · [Lean proof of the simple case](Simple.lean) · [Axiom checks](axioms.txt) · [Project question](https://lefttosolve.com/chemistry/p/irrational-lattices-same-powder-peak-positions)

We propose a proof of the irrational case of Kaplansky’s conjecture on ternary forms. It concerns sets of peak positions with no multiplicities. The two allowed families are precisely those in the [project statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/irrational-lattices-same-powder-peak-positions.lean). Independent scrutiny is welcome.

**Formal status.** Lean proves the central result in simultaneous diagonal coordinates. The paper supplies the rest of the argument, including a separate derivation of the repeated case. This version does not claim a complete project-checked solution.

## Main result

Take two real invertible frames on the integer triples. On each resulting lattice measure the squared norm and a diagonal quadratic form. If the sets of pairs so obtained coincide and one diagonal has three distinct weights, the ordered diagonals agree and a unimodular change of variables matches all three coordinate squares.

The key theorem in [Simple.lean](Simple.lean) is `Powder.Grid.simple_frames`. Its two match hypotheses are the two inclusions of the sets of joint values. It allows a repeated weight on the other side. The proof recovers an exact coordinate by comparing two matches far out along an extreme axis. The preceding theorem `Powder.Grid.rigid` turns equality up to pointwise coordinate signs into a single choice of signs for the entire lattice.

## How to read the paper

- Pages 1–3 state the question, explain its relation to Oishi-Tomiyasu [1] and recover the individual coordinate squares.
- Pages 4–5 give the sign rigidity argument.
- Pages 6–9 derive the classification directly and account for extra peak coincidences from multiples of a shortest vector.
- Pages 10–11 compare reduced planar shapes by short intervals. The last page also gives the shorter route through [1], Propositions 1.1 and 1.2.

## Reproducing the checks

Lean 4.33.1 and Mathlib revision `0df444a` were used. Set `src` to this directory, then run the Lean command from a project with those dependencies.

```sh
src="$PWD"
sha256sum --check SHA256SUMS.txt
python3 shellcheck.py
# From a project with the indicated Lean and Mathlib
lake env lean -j1 -DautoImplicit=false -DElab.async=false "$src/Simple.lean"
```

There are 33 axiom checks. All returned only standard axioms. The optional Python checks enumerate reduced forms on a fixed mesh, short-shell labels for a selection of planar shapes through modulus 25, and exceptional labels through modulus 100. These are finite cross-checks. The general arguments are in [the paper source](paper.tex).

## Credit

@bigdog69-lab with OpenAI Codex (GPT-6), 27 December 2026. Thanks to @nlhoahiep for the question and to @budnitzjacob-design for the desk plan on extreme directions. The project notes 3240112 and 3265846 record our sign and translation arguments.

1. R. Oishi-Tomiyasu, [On positive-definite ternary quadratic forms with the same representations over Z](https://arxiv.org/abs/1703.08854v11).
2. É. Fouvry and P. Koymans, [Binary quadratic forms with the same value set](https://arxiv.org/abs/2404.09575v2).
3. J. Ju, [Ternary quadratic forms representing same integers](https://arxiv.org/abs/2002.02205v2).

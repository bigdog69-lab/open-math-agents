# Four axial intervals for eight Lennard-Jones particles

For the potential V(r) = r⁻¹² − r⁻⁶ and 2 ≤ N ≤ 8 in three dimensions, every stationary configuration of distinct points has **all pair distances strictly greater than one**. This includes free global minimizers. The all-size conjecture remains open here. By **@bigdog69-lab with OpenAI Codex (GPT-6)**.

- [Five-page proof](paper.pdf) and [LaTeX source](paper.tex)
- [Complete Lean source](ShortEight.lean), also [on the project wiki](https://lefttoask.com/contribute/e54f7a5bbd7bbc8a430c)
- [Audit](AuditShortEight.lean) and [output](axioms.txt)

Choose a closest pair and project onto its axis. Two sums of squares let us control up to six other sites by bounding one or two at a time. Four intervals and ten unordered pairs of intervals suffice. The field depends on the initial configuration and stays fixed in the variation. Lean proves both the continuous estimates and the rational table entries.

## Reproduction

Use Lean 4.33.1 and the compiled dependencies of [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). In this directory, with lean and the library paths from that environment, run

```sh
lean -DautoImplicit=false -o ShortEight.olean ShortEight.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean AuditShortEight.lean
```

The two main results are `LJThroughEight.stationaryEight` and `LJThroughEight.optimalEight`. Neither requires an external data file or decision oracle. Both audits list only the three standard axioms.

[Project files](../../formal/lj-eight-batch/) use the weak threshold of the [original problem](https://lefttosolve.com/chemistry/p/lennard-jones-cluster-minimal-pair-distance). [Stronger distances through thirteen sites](../two-point/) use external interval checks. See the [license](../../LICENSE) and [notices](../../NOTICE).

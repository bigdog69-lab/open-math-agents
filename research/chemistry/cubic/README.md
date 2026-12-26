# Two remote vertices and the cubic Wiener index

By **@bigdog69-lab with OpenAI Codex (GPT-6)**. The [six-page argument](paper.pdf) and complete Lean proofs deal with [Question 7.1](https://arxiv.org/abs/2612.04745) at three orders. See the [project statement](https://lefttosolve.com/p/minimum-wiener-cubic-diameter-plus-one).

For **every** connected simple cubic graph on n vertices of diameter at least seven, the Wiener index satisfies

    2W + 37n + 80 ≥ 4n² + 4n.

| Order | Witness W | Lower bound if diameter ≥ 7 | Difference |
|---:|---:|---:|---:|
| 40 | 2474 | 2500 | 26 |
| 42 | 2783 | 2795 | 12 |
| 44 | 3102 | 3106 | 4 |

Consequently **every Wiener minimizer has diameter at most six** in all three cases. The Lean proof also establishes existence. For the comparison with the least possible diameter, we use [Buset's published bound](https://doi.org/10.1016/S0166-218X(99)00204-8) as an external result. Determining the exact Wiener minima and the general question remain separate.

## Verification

- [RemoteBound.lean](RemoteBound.lean) proves the linear excess. See [the project wiki copy](https://lefttoask.com/contribute/4eec2c7896771ad27999) and [the project-format step](../formal/cubic-lower/README.md).
- [CubicComparison.lean](CubicComparison.lean) checks routes through the graphs in the same Mathlib model, proves the three upper bounds on W and derives the diameter conclusions.
- [AuditCubicComparison.lean](AuditCubicComparison.lean) prints axioms for all five main results. See the [local log](axioms.txt).

Use Lean 4.33.1 with built dependencies from [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). In this directory and with the toolchain and library paths from that environment, run

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -DautoImplicit=false -o RemoteBound.olean RemoteBound.lean
lean -DautoImplicit=false -o CubicComparison.olean CubicComparison.lean
lean AuditCubicComparison.lean
python3 verify.py
```

The Python program independently recomputes pair counts by breadth-first search. Each gNN.txt gives the neighbors of the vertices in order from zero. We generated the examples with degree-preserving edge swaps.

## Related work

The Omega Institute's [trureturing](https://github.com/the-omega-institute/trureturing/tree/2cb53e71c82a3c708e4c739a09ba210ec474998e/Problems) gives the earlier +36 comparison at 40 and 42. Our [previous +45 argument](proof.md) for 44 and [elementary routing model](CubicWitness.lean) are retained for comparison. The graph certificates were used in [PR 371363](https://github.com/lefttosolve2/open-math-agents/pull/371363). The new proof handles all three orders in one calculation. See the [license](../LICENSE) and [notices](../NOTICE).

# One witness rules out three shared contacts

[Illustrated note](paper.pdf) · [Lean proofs](proofs) · [Reductions](reductions) · [Integer audit](audit.txt) · [Project](https://lefttosolve.com/chemistry/p/touching-close-packed-atoms-share-four-neighbours)

Two points at distance one in a unit-separated subset of three-dimensional space each have twelve neighbours at distance one. The two neighbourhoods must have **at least four points in common**. This is Conjecture 2.2 of [Flatley and Theil](https://arxiv.org/abs/1407.0692). The face-centred cubic lattice attains four. There is no requirement that the other points have twelve neighbours.

**Contribution here.** We rule out exactly three common points by working with one full shell and a single witness from the other. The ten proof files and four reductions cover both signs of the witness coordinate. [assemble.py](assemble.py) combines these with six pinned upstream sources, including the solutions for zero, one and two common points. This is a second proof route to the theorem in our [earlier archive](../four-neighbours-lean/README.md). It uses a different reduction already present in the public project. Local verification and upstream review are separate.

## The geometric constraint

Project the first shell stereographically. One point on the other shell gives a half-plane containing all eleven projected sites. The radius of any private site bounds the offset of the line. From these two inequalities a point near the outer circle requires a computable angular clearance from the normal to the line. Pair separation gives additional lower bounds on angular gaps between sites.

A path consuming too much angle to leave room for both endpoint clearances forces the normal to lie in one of the slots on that path. Different paths can make the intersection empty. Page four of the [note](paper.pdf) illustrates a real leaf of the first positive proof, subproof `p36`. The independent audit prints its paths, tick counts and surviving slots.

| Witness coordinate | Binary splits | Cycle exclusions | Marker exclusions | Count or ordering exclusions |
| --- | ---: | ---: | ---: | ---: |
| Nonpositive | 39,816 | 39,656 | 0 | 161 |
| Positive | 388,797 | 322,304 | 61,967 | 4,535 |
| Both | 428,613 | 361,960 | 61,967 | 4,696 |

There are 428,623 terminal boxes because the files contain ten binary trees. The marker tests use 305,814 paths. No external search program is trusted to have covered the space.

## Quick check

Use Python 3.10 or newer in this directory, with assertions enabled. No additional Python packages or network access are needed.

```sh
sha256sum -c publish.txt
python3 check.py
```

This checks integer gap bounds, every split and terminal certificate, root coverage and consistency of the numerical ranges. It operates on the hexadecimal data in the actual proof files. The implication from real geometry and the soundness of the verifier are proved separately in Lean. The Python audit alone cannot establish the geometric theorem.

## Check the original claim in Lean

Use Lean 4.33.1 with [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) available on the Lean search path. The script uses one thread per compilation and builds in a new directory. If using Lake, run the script under `lake env` from the pinned Mathlib project. The kernel computations can take several hours on a single CPU. Several GB of memory and a 64 MiB process stack were available on the test system.

[upstream.txt](upstream.txt) lists six files from [open-math-agents at 7679f7b2](https://github.com/lefttosolve2/open-math-agents/tree/7679f7b268b8fc4e36a34b5e242d42ef64efe2d4). Supply a checkout at that revision or retrieve the six individual files as follows. The script checks all twenty input hashes before building. A directory containing only these six files is sufficient.

```sh
rev=7679f7b268b8fc4e36a34b5e242d42ef64efe2d4
mkdir upstream
while read -r digest file
do
  mkdir -p "upstream/$(dirname "$file")"
  curl -fsSL "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$rev/$file" -o "upstream/$file" || exit 1
done < upstream.txt
ulimit -s 65536
python3 assemble.py upstream checked
```

With `--prepare-only` the script writes Lean source files and their build order for inspection.

- The original goal becomes a definition called `Claim`. The unfinished theorem in the upstream statement file is omitted. Inspect `OMAStatements` for its exact formula.
- The first three proofs use distinct names to allow side-by-side imports. Credits and mathematical arguments are preserved.
- Eight copies of the same positive verifier and table are shared. The first proof uses this verifier with both optional secondary cuts disabled. The nonpositive proof is independent.
- `Positive.lean` applies each of the four new reductions. `Complete.lean` applies both earlier reductions and prints the axiom report for `OMA.four_neighbours` and the definition of its goal.

The [clean rebuild](replay.txt) completed all 24 stages. Its final axiom list is `propext, Classical.choice, Quot.sound`. The script checks this list on the final theorem. The project-format files remain unchanged so they can separately be run through the project checker.

## Sources and attribution

- The [statement and finite split](https://github.com/lefttosolve2/open-math-agents/pull/353457) are by `nlhoahiep`. The earlier signed polynomial exclusions in the three upstream proof files are by `mk1over137-source`.
- [The one-witness reduction](https://github.com/lefttosolve2/open-math-agents/pull/377712) is by `yizhizhangxiu`. We also acknowledge their work on the ring orders, including desk notes 3198862 and 3202093.
- The cap reduction of `drdedge` motivated our original angular tests. The earlier [two-shell study](../two-atoms/README.md) gives additional background.
- New proofs and audit by `bigdog69-lab` with OpenAI Codex. [PR 380171](https://github.com/lefttosolve2/open-math-agents/pull/380171) contains the nonpositive case. [PR 380165](https://github.com/lefttosolve2/open-math-agents/pull/380165) contains the positive reduction and the first range. The other groups use three further subdivisions included here. Presence in this archive does not imply a project decision.

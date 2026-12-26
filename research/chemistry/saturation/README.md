# Two local rules for fullerene saturation

[**Illustrated note**](dimers.pdf) · [Left to Solve question](https://lefttosolve.com/chemistry/p/fullerene-saturation-number-constant) · [Upstream pull request](https://github.com/lefttosolve2/open-math-agents/pull/379697) · [Local classification on the wiki](https://lefttoask.com/contribute/b2c56bc63397d369e146)

**The conjecture remains open.** This directory gives an exact reformulation in Lean, a table of local matching patterns, and independently checkable matchings for finite catalogs of fullerenes. The open step is to construct suitable matchings at arbitrary orders.

## What to try next

Take a maximal matching M. Use W for an uncovered vertex and X for a vertex matched out of a given face. On that face, pay a W once if it is next to at least one X. At every directed edge ask for two conditions.

1. Its incident face is a hexagon paying exactly as many units as it has X vertices.
2. Its tail, if uncovered, receives exactly two payments from its three faces.

Having a uniform bound on the number of exceptional directed edges is equivalent to having a uniform additive upper bound on |M| − n/3. The exact nonnegative defect is at most 46 per dart and sums to 180|M| − 60n + 360. See [Dimer.lean](Dimer.lean), especially `defect_identity`, `tests_iff`, `project_h1_iff` and `clean_bound`. The definition `ProjectH1` repeats the proposed reduction's H1. The comparison theorem checks by definitional equality.

A stronger **clean** construction would suffice. Pass the face test on every hexagon, and pass the vertex test everywhere away from pentagons. This gives |M| ≤ n/3 + 10. Eight cyclic words suffice for the face test. A W receiving nothing on such a hexagon must be opposite a second W with the other four vertices paired. The classification is checked in [Faces.lean](Faces.lean). Page 2 of the note shows all eight patterns.

## Recheck Lean

Use a prepared Mathlib environment with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From its root run

```sh
lake env python3 /absolute/path/to/saturation/check_lean.py
```

The script copies the sources to a fresh temporary directory, compiles them and compares both axiom reports byte for byte. [Audit.lean](Audit.lean) checks the nine main graph statements. [FaceAudit.lean](FaceAudit.lean) checks the five pattern lemmas. The two developments are standalone and share the definitions of the letters. Import them separately.

## Check the matchings

Use Python 3.10 or later with assertions enabled. The verifier uses only the standard library and a local build of [Buckygen 1.1](https://caagt.ugent.be/buckygen/) by Brinkmann, Goedgebeur and McKay. The [release archive](https://caagt.ugent.be/buckygen/buckygen-1.1.zip) used here has SHA-256 `c151b33078913bed7f72977821d246c6dda5e01b64a53d963b5f95b65852e634`. From a copy of this directory with the archive extracted, run

```sh
gcc -O3 buckygen-1.1/buckygen.c -o buckygen
python3 replay.py ./buckygen > replay.new
diff -u replay.txt replay.new
```

[replay.py](replay.py) generates the planar codes in Buckygen's default order, checks their SHA-256 and reconstructs the facial cycles. It checks incidence, disjointness, maximality, size, the local rules and the defect sum for each matching in [witnesses.txt](witnesses.txt). It also performs an unrestricted exhaustive lower-bound search at order 26. Completeness up to isomorphism relies on Buckygen. No exhaustive graph generation is claimed in Lean.

- The all-graph run contains 16,098 graphs at even orders 20 through 66. The isolated-pentagon run contains 5,738 at even orders 60 through 108. Their only overlap is the isolated-pentagon graph at order 60.
- Every stored witness is clean and has 3|M| ≤ n + 1. In the isolated-pentagon run every witness has 3|M| ≤ n. These bounds concern only the listed finite samples. Most witnesses have no accompanying optimality proof.
- A header in `witnesses.txt` gives the group, order, record count and SHA-256 of the planar-code stream. Each following line is a hexadecimal integer. Pad its binary representation on the left to 3n/2 bits. The bits in order, most significant first, correspond to the lexicographically sorted undirected edges (smaller endpoint first). One selects an edge.
- In [replay.txt](replay.txt), rows after the group label give order, count, maximum number of exceptional darts and the histogram of 3|M| − n. The totals also report the maximum number of exceptions.

## Search for new witnesses

The optional [find.py](find.py) uses a SAT encoding with one variable for each possible unmatched site, one for each edge, and selectors for rotations of the eight words. A lower bound on the number of unmatched sites imposes an upper bound on size. The solver can find a different witness for the same graph. Install `python-sat==1.8.dev24` in a separate Python environment to run it. The index in each group and order starts at zero.

```sh
python3 find.py ./buckygen all 26 0
python3 find.py ./buckygen ipr 108 1200
```

Search failure at a specified bound would concern the clean conditions. The original conjecture allows exceptions. The verifier does not depend on this solver.

## Sources and credit

The question and discharging method are from Vesna Andova, František Kardoš and Riste Škrekovski, [Sandwiching saturation number of fullerene graphs](https://arxiv.org/abs/1405.2197), sections 4 and 5. Graph definitions are taken from @nlhoahiep's Left to Solve statement, with its open assertion omitted. Earlier project notes 3095420 and 3098672 by @Harry-Jing and 3168147 by @seionwon discuss local defects, finite checks, counting and special cases. This contribution by @bigdog69-lab with OpenAI Codex (GPT-6) formalizes the two-way characterization and classification, and supplies a reproducible set of witnesses. See the accompanying LICENSE and NOTICE for the project source terms.

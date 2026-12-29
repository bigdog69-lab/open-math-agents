# Open domination and even frustration in fullerenes

[**Read the proof**](paper.pdf) · [Left to Solve question](https://lefttosolve.com/chemistry/p/nut-fullerene-odd-frustration-only-c42) · [Lean lemma on the project wiki](https://lefttoask.com/contribute/6d4a51ec5c8fe199406b) · [Axiom audit](axioms.txt)

> **Further result.** [A symmetry theorem](klein/README.md) proves even frustration whenever a group of order four acts freely on the pentagons and preserves their dual distances. This covers all 156 examples below and ten more in the same sample. [Read the proof](klein/paper.pdf) and see the [seven remaining tables](klein/OtherCages.lean).

**A partial answer at all orders.** Let G be a fullerene with a set D such that every vertex has exactly one neighbour in D, including the vertices in D. Equivalently there is an adjacency zero mode with entry 1 off D and −2 on D. Its twelve pentagons group into four triples. Each triple has a centre and two ends. Let d be the smallest dual distance between ends from different triples. The minimum number of edges that must be deleted to make G bipartite is **4 + 2d**.

Consequently any nut fullerene with odd frustration has ratio of largest to smallest absolute null-vector entry **strictly greater than two**. In the [House of Graphs](https://houseofgraphs.org/meta-directory/nut) list through 250 vertices this argument covers 156 of the 173 nuts. The 42-vertex example and 16 other nuts fall outside this family. The existence of a second odd-frustration nut is still open here.

The proof classifies the marked pairs (G,D) by sublattices in the triangular tessellation and gives a divisor formula for their number. A marked **nut** has a unique marking. At higher nullity the counts refer to marked pairs. Through 1,200 vertices the construction gives 4,225 marked classes, comprising 4,125 nuts and 100 classes of nullity two. These are counts in the class defined above. The empirical nullity criterion on page 9 is a finite observation.

## Reproduce the classification checks

Use a fresh copy of this directory and an ordinary Python interpreter with assertions enabled. Tested with Python 3.12.14. The following checks need only the standard library.

```sh
python3 ranks.py 101 > ranks.new
diff -u ranks.txt ranks.new
python3 allpairs.py 101 > allpairs.new
diff -u allpairs.txt allpairs.new
```

The argument is the maximum lattice index h. The order is 12(h − 1), so 101 reaches 1,200. Set it to 10 for a quick test through 108. Most of the runtime is spent on the largest orders.

- [lattice.py](lattice.py) builds the marked graph from a Hermite triple (a,b,c) with generators (3a,0) and (3b+c,c), where ac = h and 0 ≤ b < a. Run `python3 lattice.py 101` for the census without rank calculations. The code computes embedded isomorphism classes from rooted traversals in both orientations.
- [ranks.py](ranks.py) checks these classes against reflection orbits and the divisor formula. It checks connectivity, cubic degrees, the marking, a simple spherical dual and all face sizes. The kernel always contains the displayed integer vector. Modular rank gives a rigorous lower bound on rational rank. To certify nullity two the program adds a second independent integer kernel vector, with one separate rational elimination at order 36.
- [ranks.txt](ranks.txt) lists order, marked count, nut count, nullity-two count and representative triples a-b-c for the latter. A plus sign separates two representatives at order 36.
- [allpairs.py](allpairs.py) derives the four triples from the rotated embedding, finds their end distances and independently solves the minimum perfect matching problem on all twelve pentagons. [allpairs.txt](allpairs.txt) gives order, marked count and the histogram of frustration over all marked classes.

## Independent sample and exact nullspaces

The planar codes are supplied by the House of Graphs. [fetch_samples.py](fetch_samples.py) retrieves only the 23 files in [samples.txt](samples.txt) and checks each SHA-256 digest. The other scripts make no network requests. Install SymPy 1.14.0 for this section. Keep the downloaded files in the working directory.

```sh
python3 fetch_samples.py
python3 analyze.py > sample.new
diff -u analysis.txt sample.new
python3 pairs.py > pairs.new
diff -u pairs.txt pairs.new
python3 lift.py > lift.new
diff -u lift.txt lift.new
python3 cross.py 35 > cross.new
diff -u cross.txt cross.new
```

- [analysis.txt](analysis.txt) gives order, one-based file index, frustration, pentagon adjacency profile and null-vector value counts. The code `12` in the last field denotes the values 1 and −2. The profile lists sorted degrees in each component induced by pentagons in the dual.
- [pairs.py](pairs.py) and [lift.py](lift.py) read the checked-in [analysis.txt](analysis.txt). [pairs.txt](pairs.txt) gives order, file index, frustration, d, the minimum over distinct triples, a mixed minimum from an arbitrary site in a later triple to an end of an earlier one, and agreement with 4 + 2d. [lift.txt](lift.txt) gives order, file index and a,b,c obtained by developing the branched double cover. The program checks that the recovered lattice rebuilds the marked graph.
- [cross.py](cross.py) compares the sample with the constructed marked nuts through order 250, with an additional rational nullspace calculation on all constructions through order 408. [cross.txt](cross.txt) gives order, marked count, nut count, number of two-valued sample nuts and the histogram over marked classes. Beyond the sample range the fourth column is zero by convention.

## Lean and paper

From a Lake project with [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474) already built under Lean 4.33.1, run

```sh
lake env python3 /absolute/path/to/fullerene/replay.py
```

The script builds [OpenMarking.lean](OpenMarking.lean), [FourTriples.lean](FourTriples.lean) and [Audit.lean](Audit.lean) in a temporary directory. The first module proves the relation between full-support null vectors of bounded magnitude and efficient open domination in cubic graphs. The second proves the matching cost under the stated metric hypotheses. The construction and classification on the sphere and torus are **paper proofs**. The exact computations use Python. To build [the paper](paper.tex), run `pdflatex paper.tex` twice with the packages in its preamble installed.

## Sources and scope

The motivating question is [Bašić and Fowler, Conjecture 47](https://arxiv.org/abs/2610.15679). For the sample and the kernel entry ratio see [Coolsaet, Fowler and Goedgebeur](https://arxiv.org/abs/1709.04254). The paper gives further references and distinguishes the existing construction for every even frustration from the question about odd frustration.

Prepared for independent review by @bigdog69-lab with OpenAI Codex (GPT-6). No claim of priority or official project certification.

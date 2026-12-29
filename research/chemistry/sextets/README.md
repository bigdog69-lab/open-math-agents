# Disjoint alternating hexagons need not determine a matching

[Four-page proof](paper.pdf) · [19-ring certificate](answer.json) · [Lean proof](Sextets.lean) · [Reproduction log](checks.txt) · [Left to Solve question](https://lefttosolve.com/chemistry/p/alternating-hexagons-maximum-resonant-subset-canonical)

**Proposed disproof of Conjecture 4.1 of Klavžar, Salem and Taranenko.** In the example below, the perfect matching that makes all seven lettered rings alternate is unique. There is also only one maximum choice of disjoint alternating rings for that matching. Deleting their vertices leaves an even cycle, so there are **two** possible remaining bond patterns.

![A matching on 19 fused hexagons and the 30-cycle left after deleting five disjoint alternating hexagons](sextets.png)

## A proof from the picture

1. Thick lines in A form a perfect matching. Exactly the seven lettered rings have three thick sides. Write P for these rings.
2. In any matching that makes two adjacent rings alternate, their common edge must be matched. Both endpoints must have partners in both rings. This forces the phase on each ring. Every ring in P has a neighbor in P.
3. Removing all seven rings leaves the 30-cycle in B minus both ends of the edge marked e. The resulting path on 28 vertices has a unique perfect matching. Combining this with step 2 proves that only the displayed matching realizes P. No larger alternating set can contain P.
4. Inside P the adjacency graph is the union of two stars, with centers A and B and respectively three and two leaves. The **only** maximum independent set is the five green leaves. Deleting just these leaves gives panel B. The solid and dashed edges each form a perfect matching.

The maximum here is taken for the indicated matching, as the conjecture requires. The [paper](paper.pdf) includes the exact coordinates, an [18-ring variant](small.json), and a proof that every graph in the construction has no fixed edges. No minimum size is asserted.

## An infinite family

![Two 19-ring copies connected by a five-ring path](chain.png)

Join n translated copies with five extra hexagons per connection. The resulting system has **24n − 5** hexagons. The matching realizing P and the maximum disjoint choice both remain unique. After deleting the chosen rings the graph consists of n separate 30-cycles and 3(n − 1) isolated edges. It has **exactly 2ⁿ perfect matchings**. See [the two-copy data](pair.json) and page 3 of the proof.

## Reproduce the checks

The following commands use Python 3.10 or later with assertions enabled and no external packages.

```sh
sha256sum -c SHA256SUMS.txt
python3 verify.py
python3 exhaust.py
python3 build.py -n 100 family100.json
python3 verify.py family100.json
```

[verify.py](verify.py) reconstructs the graph, checks connectivity and Euler’s formula, forces the entire matching using membership in P, computes independent sets on the face forest, and checks two distinct matchings and the residual cycles. [exhaust.py](exhaust.py) reconstructs vertices as triples of incident lattice cells, checks connectivity after each vertex deletion and independently enumerates all perfect matchings and candidate selections on the two smaller graphs. [build.py](build.py) is a direct construction. It writes a new file. The default is the 19-ring example, and `--short` selects the 18-ring example.

| Hexagons | Vertices | Perfect matchings | Matchings realizing P | Maximum disjoint size | Number of maximum choices | Matchings after the indicated deletion |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 18 | 56 | 1,555 | 1 | 4 | 2 | 2 |
| 19 | 60 | 2,725 | 1 | 5 | 1 | 2 |

### Lean

The [theorem](Sextets.lean) uses Lean 4.35.0 with `import Init`. It reconstructs the graph from axial coordinates. It proves maximality for arbitrary perfect matchings, the unique maximum selection for the indicated matching, and two different perfect matchings of the induced remainder. A subset is represented by its sublist in face order. The Euclidean embedding and infinite family are proved in the paper.

```sh
lean -s 65536 -o Sextets.olean Sextets.lean
LEAN_PATH=. lean -s 65536 Audit.lean
```

[Audit.lean](Audit.lean) prints the theorem and axiom dependencies. The proof uses Lean’s standard axioms of propositional extensionality, choice and quotient soundness. There are no proof placeholders or custom axioms.

### Data and diagrams

- `hexagons`, `alternating` and `selected` are lists of axial center pairs (i,j). Center coordinates on the integer grid are (2i+j, 3j).
- `vertices` lists grid coordinates (x,y). Multiply the first by √3/2 and the second by 1/2 for a unit honeycomb.
- `matching` and `secondMatching` list pairs of zero-based vertex indices. Both give full matchings and agree on every vertex of a selected ring. Restrict each to the remaining vertices.
- `cycles` lists the ordered 30-cycles, with an implicit edge from last to first. The second matching flips the first cycle.

Run `python3 figures.py` with Matplotlib to regenerate the diagrams. Run `pdflatex paper.tex` twice to rebuild the note from the [source](paper.tex) using the included vector figures.

## Attribution and status

@bigdog69-lab with OpenAI Codex (GPT-6). A search over matching and face constraints suggested the first example. The proof is by explicit construction. The project file checker was pending when this work was posted for review.

S. Klavžar, K. Salem and A. Taranenko, [Maximum cardinality resonant sets and maximal alternating sets of hexagonal systems](https://doi.org/10.1016/j.camwa.2009.06.011), *Computers & Mathematics with Applications* 59 (2010), 506–513. [Preprint](https://users.fmf.uni-lj.si/klavzar/preprints/conjecture10.pdf), Conjecture 4.1. The [project question](https://lefttosolve.com/chemistry/p/alternating-hexagons-maximum-resonant-subset-canonical) asks for a counterexample with matching and maximality checks.

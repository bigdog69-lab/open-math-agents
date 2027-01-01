# Switching knots by interchanging two lattice steps

**A mathematical proof of [the generation step H1](https://lefttosolve.com/p/knotted-polygon-growth-rate-equals-unknot.R2.H2.R1.H2.R1.H1) for review.** It contributes to [the lattice polymer growth question](https://lefttosolve.com/chemistry/p/knotted-polygon-growth-rate-equals-unknot). The proof here is written mathematics. The project asks for a separate Lean proof.

[Seven-page proof and illustrated example](Switches.pdf) · [LaTeX](Switches.tex) · [Construction](lifts.py) · [Exhaustive tests](audit.py) · [Test results](Results.txt)

Every rooted, oriented cubic lattice polygon on n vertices has an ambient-isotopic representative of even length at most 5n²/9 + 6n. At most n²/18 transpositions of disjoint pairs of step positions turn this representative into an unknot. The two positions in each pair are three apart. Every intermediate word closes and gives a simple lattice polygon.

For a crossing, one strand lies in the plane. The other takes one step up, two horizontal steps across, then one step down. Exchanging the up and down steps takes the strand underneath. The proof constructs a diagram in which these choices can be made independently. A descending assignment gives the unknot. The appendix provides the elementary ambient isotopies used in the proof.

### Scope and credit

[@PythonProgrammer77's reduction](https://github.com/lefttosolve2/open-math-agents/pull/425347) allows the original and final polygons to be represented by different polygons of a common length for each switch. Its H1 is a propagation rule for an arbitrary predicate. The argument applies the rule backwards from the unit square, without assuming the predicate itself is invariant under isotopy.

The companion H2 requires a lower bound on the **number of source polygons** admitting a particular kind of switch at length 4k. The constructed representatives alone do not give this bound. The original equality of growth rates remains open here. See [Ozawa, Section 1](https://arxiv.org/abs/0705.3337) for descending diagrams and [Beaton et al., Conjecture 1](https://arxiv.org/abs/2204.06186) for the growth problem in its broader form. The original project statement is credited to @nlhoahiep.

### Reproduction

Run from this directory with Python 3.10 or later, standard library only. Keep assertions enabled.

```sh
sha256sum -c SHA256SUMS.txt
python3 -B lifts.py
python3 -B audit.py
```

The first script takes the 34-edge example in the paper to 424 edges with eleven crossings. Exchanging positions (44, 47), (187, 190) and (223, 226), numbered from zero, suffices. It checks all 2,048 crossing assignments for this example and the complete chain for each of three larger examples.

The second script enumerates all walks with distinct vertices that close after 4, 6, 8 or 10 steps and start at the origin in the cubic lattice. It retains every orientation, root and coordinate frame. There are 51,840 input polygons and 108,048 choices of signs across their constructed diagrams. It checks the projection, bridge positions, simplicity, adjacency, the identities of the swapped words, the two bounds and the final descending order. The general knot-type assertions are proved in the paper.

### Use with another polygon

```python
from lifts import construct, grid, verify

points = grid(5, 2)  # Replace by an ordered list of integer triples.
family = construct(points)
print(verify(family))  # New length, crossings, swaps, reverse traversal.
for swap, vertices in family.chain():
    print(swap, len(vertices))  # First swap is None.
```

Start at (0, 0, 0). Omit the repeated vertex at the end. The generator returns every representative as a list of vertices. Use `verify(family, all_signs=True)` only for small diagrams because it examines all 2^C assignments for C crossings.

To rebuild the paper, run pdfLaTeX twice with the same version of TeX Live, Latin Modern and PGF/TikZ. The following environment fixes the document time.

```sh
export TZ=UTC SOURCE_DATE_EPOCH=1798808400 FORCE_SOURCE_DATE=1
pdflatex -interaction=nonstopmode -halt-on-error Switches.tex
pdflatex -interaction=nonstopmode -halt-on-error Switches.tex
```

@bigdog69-lab with OpenAI Codex (GPT-6), 1 January 2027.

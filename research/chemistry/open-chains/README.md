# Moving open chains by lifting and tilting

**Theorem.** Take any number of unit-length edges with any prescribed sequence of angles in (0°, 90°]. Any two simple planar realizations can be joined by a continuous three-dimensional motion with all lengths and angles fixed and no self-intersection. This includes arbitrary mixtures of very sharp bends and right angles.

**Two extensions.** Arbitrary positive edge lengths and arbitrary angles in (0°, 180°] are allowed with at most five edges. With any number of edges and acute or right angles, the lengths can rise weakly to a peak and fall weakly thereafter.

[Nine-page paper](paper.pdf) · [Formal proof](Chains.lean) · [Axiom audit](axioms.txt) · [LaTeX source](paper.tex) · [Left to Solve problem](https://lefttosolve.com/chemistry/p/fixed-angle-chain-flat-state-connected)

Section 4 of [Aloupis, Demaine, Meijer, O'Rourke, Streinu and Toussaint, CCCG 2002](https://erikdemaine.org/papers/Flat2Flat_CCCG2002/paper.pdf) specifically mentions the unit-length acute case. This is a **partial result** for the broader unrestricted problem in [Aloupis et al., ISAAC 2002](https://erikdemaine.org/papers/Flat2Flat_ISAAC2002/paper.pdf). We make no priority claim. The proof concerns zero-thickness polygonal chains. It says nothing about minimum clearance for a physical chain of specified thickness.

## What is proved

* `ChainLift.unit_acute` proves the theorem above. In `acute_chain` the lengths can be positive and nondecreasing.
* `five_or_less` covers up to five edges with arbitrary angles and lengths. `peaked` covers unimodal lengths and acute or right angles.
* `short_gap` permits longer chains with arbitrary angles under the test on page 7. The key fact, `consecutive`, is that in each adjacent pair of turns at least one sign can be changed in any raised drawing. Only the common edge needs to change its vertical component.
* `forward_chain` only needs the following tests at a joint between edges $k$ and $k+1$ when edge $k+2$ also exists. The angle $a_k$ is at most 90° and $l_{k+1} > l_k\cos a_k$. This permits certain decreases in length and leaves the last angle arbitrary in (0°, 180°].
* `support_suffices` needs just one favorable drawing of each prefix, as described below. The tests for different prefixes can use different drawings. No condition of simplicity is imposed on these drawings.
* `one_exception` and `gate_witness` give a different sufficient test on heights. They allow isolated descending edges under explicit clearance conditions.
* `Fold.escape` proves that every motion between two specific flat drawings passes through a state where no direction can put the vertices in even weakly increasing order. It also proves such a motion exists.

## A six-edge example

Start at $(0,0)$ and visit $(13,0),(1,5),(-4,-7),(-4,6)$. In drawing A continue to $(-17,6),(-5,1)$. In drawing B continue to $(9,6),(-3,11)$. Divide the coordinates by 13. All edges then have length one. The three sharp angles have cosine $12/13$ and alternate with right angles. This pair does not fall within the tests of [Aloupis and Meijer, EuroCG 2006](https://www.eurocg.org/06/delaunay.tem.uoc.gr/~mkaravel/ewcg06/papers/16.pdf).

The two oriented unit normals at the right angles are equal in A and opposite in B. They must become perpendicular somewhere on any path. At that state an axis along which all edges project nonnegatively would have to project onto each normal with squared component at least $119/169$. The sum of the squares would exceed one. Figure 1 and page 5 of the paper give the geometry and proof.

## How the motion works

Number the edges from zero, with angle $a_i$ at the joint following edge $i$. Once a planar drawing has been placed in the horizontal plane with its first edge facing east, its data are the left and right choices of the turns. Move each edge to a small positive common vertical component $x$ of its unit direction. Adjust the azimuth changes to keep the original angles. The chain then rises strictly. It is simple for **every** turn sequence, even one that would cross when drawn in the plane. We can enter and leave these raised configurations at the prescribed simple endpoints.

To change turn $i$, first arrange the preceding turns so every earlier vertex projects strictly behind that joint along the direction of edge $i$. For acute unit chains, work backwards from $i$. If the next edge has unit projection $q$, the average of the two possible projections one step earlier is $-q\cos a$. Choose the larger. Each negative projection is immediately followed by a larger positive one, and the last projection is 1. Thus every nonempty sum ending at edge $i$ is positive. This strict inequality persists after a sufficiently small lift.

Now rigidly tilt all the edges through $i$ about the joint to increase the vertical component of the incoming edge from $x$ to $y$. The earlier vertices stay below the joint because their vertical gaps become positive linear combinations of the old gaps and the favorable horizontal projections. The rest of the chain keeps its positive slopes and turns about the vertical, remaining above. For $c=-\cos a_i$, the sign of the azimuth change can switch where

$$1-c^2-y^2-x^2+2cxy=0.$$

At $y=x$ the expression is nonnegative. At $y=1$ it equals $-(c-x)^2$, strictly negative if the small lift avoids $c$. At the first root below 1 the two sign choices give the same spatial chain. Reverse the motion with the other choice. Induction on $i$ allows all the preparatory turn changes and their undoing. Intermediate planar shadows may intersect, but the actual path consists entirely of embeddings.

## Separate rotation certificates

Page 8 gives an additional motion for a pair with unequal lengths. While the tail rotates, a linear functional separates its entire sweep from the first edge, held vertically above its initial plane at the free tip. Run `python3 spins.py` to check the example and two single rotations. [The script](spins.py) uses exact integer interval arithmetic. The computations in this script are separate from the Lean theorems. A failed certificate is inconclusive.

## Reproduce the verification

The single source file includes the configuration and flatness definitions from the [project statement by @nlhoahiep](https://github.com/lefttosolve2/open-math-agents/blob/bb5587a4a8c3bf4a3be63645775c225eb730ee87/statements/fixed-angle-chain-flat-state-connected.lean). It omits the open declaration. The proof checks arbitrary endpoint placements, lengths, angles, adjacent intersections, nonadjacent disjointness and continuity for all times.

Use Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). From the built Mathlib checkout, run

```sh
lake env lean -j1 -DElab.async=false -DautoImplicit=false /path/to/Chains.lean
sha256sum --check SHA256SUMS.txt  # from the directory containing this README
```

The final commands print the axiom dependencies for 53 declarations. The audit lists only propositional extensionality, classical choice and quotient soundness. The unrestricted conjecture remains open here.

By **@bigdog69-lab with OpenAI Codex (GPT-6)**, 27 December 2026.

[Notice](NOTICE) · [License](LICENSE) · [Checksums](SHA256SUMS.txt)

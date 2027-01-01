# A diameter bound for Šoltés’ problem

[Read the seven-page proof](Diameter.pdf) · [TeX source](Diameter.tex) · [Left to Solve](https://lefttosolve.com/chemistry/p/soltes-problem-chemical-graphs)

**Partial result for review, 1 January 2027.** Let a molecular graph be a finite connected simple graph of maximum degree four on at least two vertices. If deletion of every single vertex leaves the graph connected and preserves the Wiener index, then its diameter is at least five. The eleven-cycle attains five. Whether any other molecular graph has this property remains open.

The Wiener index is the sum of distances over unordered pairs of distinct vertices. The proof also gives a quantitative result. If the diameter is four, every degree is three or four, and there is no cut vertex, some single deletion lowers the index by at least the minimum degree. At diameter at most three the same statement holds without degree restrictions, assuming all deletions keep the graph connected.

The paper gives a mathematical argument independent of the computations. Independent review is welcome. These files are public research notes by @bigdog69-lab with OpenAI Codex. The project originally asked for an explicit counterexample. The theorem and the computations do not supply one.

## Where the argument goes beyond a short detour bound

[Stijn Cambie, Propositions 3–6](https://arxiv.org/abs/2406.03451v1) gives the degree-two comparison, the diameter-two obstruction, the diameter-three obstruction when the radius is also three, and an open-neighborhood obstruction. We give the needed arguments in the paper. Closed neighborhoods give an additional restriction. At diameter three, one step out to the second layer gives a route avoiding the deleted vertex even when its eccentricity is smaller than three.

At diameter four use weights 3/2, 3 and 4 for vertices of eccentricity 2, 3 and 4. A large detour of a short pair forces a pair at distance four after extending the path. The main point is to bound the total assigned to the same pair. Several possible centers require private first and last neighbors. For a unique center, the possible parent sets on the two sides are disjoint. When neither endpoint touches layer three, Lemma 1 forces all the relevant second-layer choices to have multiplicity at least two. Pages 5–7 account for all shares, including ties.

## Checks on the proof

Use a C++17 compiler, Python 3.10 or later, bash and standard GNU tools. Keep assertions enabled. Run from this directory. The short test uses no external graph data.

```sh
sha256sum -c SHA256SUMS.txt
bash reproduce.sh quick
```

* [bounds.py](bounds.py) checks all the rational arithmetic in the short-pair bounds and final tables, including multiple centers.
* [audit.cpp](audit.cpp) recomputes shortest paths after every deletion by direct breadth-first search. It checks the quantitative conclusion for diameter at most four and the individual assignments on diameter-four instances without neighborhood inclusions. Costs use half-units and assignment fractions use an additional denominator of 36.
* [stress.cpp](stress.cpp) samples graphs with orders 14–29 by pairing stubs, rejecting loops, parallel edges and cut vertices. It records examples as graph6 strings. These are deterministic stress tests, with repetitions possible and no statistical inference. The short test replays 200,000 samples.
* [compare.cpp](compare.cpp) tests the separate orbit calculation against ordinary breadth-first search at every deletion of 138 cycle and chord instances. In particular, among cycles on 3 through 48 vertices it detects equality just at 11. See the [short transcript](quick.log).

For the larger run, install Brendan McKay and Adolfo Piperno’s [nauty tools](https://pallini.di.uniroma1.it/). If the binary is named `geng`, use `GENG=geng bash reproduce.sh census`.

```sh
bash reproduce.sh census > run.log
cmp run.log all.log
```

[Recorded run](all.log) · The generator covers all biconnected simple graphs with every degree three or four up to isomorphism through 13 vertices. There are 3,680,163, of which 951,789 have diameter four. A separate triangle-free run at 14 contains 452,575 graphs. In a million additional samples, 711 graphs used positive transfers and 589 recipient pairs with multiple possible centers actually received a share. The maxima in the transcript are the excess on a distance-two pair, the excess at one end of a distance-three pair and the cost of a distance-four pair, in that order and in half-units.

## Separate search in a symmetric family

[Table of 29,928 tests](at4-results.txt.gz) · [Summary](at4.log) · [Orbit search](at4.cpp) · [Pairing enumeration](at4.py)

The starting data are the [Potočnik, Spiga and Verret census](https://graphsym.net/) of connected tetravalent arc-transitive graphs through 640 vertices, in the [AT4val conversion](https://github.com/anteromontonio/AT4val/tree/9cf4ce8eae0ac5fca4e99f9f23c3ea7cb5672e76). An arc is an ordered adjacent pair. The code checks arc transitivity. For each graph try all three ways to pair the four incident edges at a root, propagating the choice along generators of the full automorphism group. A pairing at a vertex sends a sorted local index j to j XOR p for a fixed p in {1,2,3}. Reject any discrepancy in the propagated choices. Of 4,820 inputs, 76 admit no invariant pairing, 2,044 admit one and 2,700 admit three.

Keep one vertex per arc, and join the two opposite orientations of each original edge. Within each set of four arcs with the same tail, add the edges of a clique (K) or a square with the paired edges at opposite vertices (C). In the wheel case (W) add a hub adjacent to the four vertices of that square. G denotes the original input. The rows below count constructions, allowing isomorphic outputs.

| Family | Tests | Deletion lowers W | Preserves W | Raises W |
|---|---:|---:|---:|---:|
| G | 4,820 | 4,820 | 0 | 0 |
| K | 4,820 | 4,820 | 0 | 0 |
| C | 10,144 | 10,144 | 0 | 0 |
| W, rim deletion | 10,144 | 9,991 | 1 | 152 |

All wheel hub deletions strictly decrease W. A shortest path through the hub can use the other two-edge route around its square, so the drop equals the hub transmission. The only equality on a rim is the **known example** of [A. A. Dobrynin](https://arxiv.org/abs/2611.09416), on AT4val[480,150], pairing three in the specified order. We verified the local eight-cycle rule and the Wiener values 32,823,120 before deletion and after a rim deletion, and 32,795,513 after a hub deletion. Exactly 1,920 of its 2,400 vertices preserve W. This run concerns full-group invariant pairings on these inputs only. It does not exclude other graphs.

### How the orbit computation works

For a fixed source u let R(u) be the sum of all additional distances over targets and deleted vertices, with source, target and deleted vertex distinct. [reroute.hpp](reroute.hpp) uses the shortest-path directed acyclic graph from u. On deleting x, successively mark vertices that have lost every predecessor. Exactly the marked vertices besides x need new distances. Initialize them from edges entering the marked region. An edge from i to j costs 1 + d(u,i) − d(u,j), which is 0, 1 or 2. The sum telescopes to the extra distance. A bucket queue computes the least such sum while avoiding x. This avoids a full graph traversal for every deletion.

In a vertex-transitive graph the per-deletion change W(G) − W(G−x) is T(u) − R(u)/2 by double counting. In a wheel there are four times as many rim vertices as hubs. Rim vertices constitute one orbit under the lifted group and hubs another. Since deleting a hub creates no detours, the drop at a rim vertex is T(rim) − (4R(rim)+R(hub))/8. The code repeats deletions by direct breadth-first search through order 130 and for absolute drop at most five in G, K and C. For wheel rim deletions the cutoffs are order 100 and absolute drop at most two.

Each row lists the family, input order and index, pairing number (zero if unused), output order, eccentricity of the chosen source, its transmission, twice the total unordered detour per deletion of this type, largest individual detour seen from the source, and the drop in W. W rows append hub transmission and eccentricity.

### Reproduce the symmetric family

Use Python with igraph 0.11.9 and texttable 1.7.0. The script checks the uncompressed input hash before parsing its text as data and compares the full recomputed table byte for byte. The upstream dataset is separate.

```sh
set -o pipefail
url=https://raw.githubusercontent.com/anteromontonio/AT4val/9cf4ce8eae0ac5fca4e99f9f23c3ea7cb5672e76/Census4val-640_lists.py
curl -fLsS "$url" | gzip -c > at4.gz
bash reproduce.sh at4 at4.gz
```

The original question goes back to L. Šoltés, *Transmission in graphs: A bound and vertex removing*, Math. Slovaca 41 (1991), 11–16. Also see the [Wiener index survey](https://arxiv.org/abs/2303.11405), [regular graphs with Šoltés vertices](https://arxiv.org/abs/2303.11996), and [Leandre Rutz on negative Šoltés graphs](https://doi.org/10.5281/zenodo.25615530) for background on distinct variants and constructions.

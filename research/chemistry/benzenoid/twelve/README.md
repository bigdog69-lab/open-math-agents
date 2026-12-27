# Benzenoids with twelve hexagons

[Result through twelve](../README.md) · [Signed-cover implication in Lean](../SignedCovers.lean) · [Pairing totals](totals.txt) · [Independent enumeration](fixed12.txt)

**Zero flux is an energy minimizer for all 669,584 hole-free benzenoids with twelve hexagons, for every real phase assignment**, subject to the external integer checks described here. Including the previous orders gives **849,285 shapes**, of which **739,402** have interior vertices. The general conjecture remains open.

The ordering of energies follows the [project convention](https://lefttosolve.com/chemistry/p/benzenoid-zero-flux-minimises-huckel-energy). Zero flux maximizes the sum of absolute eigenvalues. The result allows equality. The proof uses a coefficient inequality for signed covers, with no numerical diagonalization or sampling of magnetic phases. The Lean theorem `Rim.energy_of_packed` proves the implication from the packing condition for arbitrary graphs in the formal problem. Enumeration, graph conversion, the construction of the packing and its finite verification use separate programs.

## What was checked

| Quantity at order twelve | Result |
| --- | ---: |
| Connected polyhexes up to all lattice symmetries | 683,101 |
| Hole-free shapes up to all lattice symmetries | 669,584 |
| Hole-free shapes with interior vertices | 588,463 |
| Hole-free shapes up to translation alone | 8,022,273 |
| Shapes passing the sufficient condition | 669,584 |
| Nontrivial support sizes across the shapes | 10,564,741 |
| Rows of the checked pairing ledgers | 11,703,770,412 |
| Unresolved shapes | 0 |

### Two ways to enumerate

[shapes.py](../shapes.py) adds one cell at a time and takes the least representation under the dihedral group and translations. It retains holed shapes at intermediate stages and tests each final shape both by the Euler characteristic and by flood fill.

[fixed.cpp](fixed.cpp) counts shapes with rotations and reflections kept distinct. Anchor the least cell at the origin. Maintain a list of occupied or previously offered cells and an ordered list of available boundary sites. At each branch take the first available site belonging to the desired final shape and forbid all skipped sites in that branch. New neighbors go at the end. This traversal reaches each connected set exactly once. Indeed, until the entire set has been selected, connectivity provides at least one eligible boundary site, and the rule forces which one is taken. The Euler characteristic uses the number of adjacent pairs and incident triples added at each step.

For the supplied list the second program also checks strict ordering, distinct cells, connectivity, exterior reachability and minimality in each orbit. It counts triple corners directly from vertex coordinates. Summing the distinct orientations for each representative gives exactly the independent traversal's counts for **each number of interior vertices**. This checks completeness as well as absence of duplicates. Through eleven cells the same comparison gives [these totals](fixed1-11.txt).

### Two ways to count the signed covers

[flows.hpp](flows.hpp) builds the bond graph from incidence at corners. It generates oriented simple cycles modulo simultaneous reversal, combines disjoint cycles and counts all completions by a matching polynomial on unused vertices. To speed up that last step it multiplies the polynomials of disconnected components. A connected remainder uses deletion at a leaf when possible.

[permute.cpp](permute.cpp) independently draws all six sides of each cell and requires the resulting adjacencies to agree. Its second count works row by row on the signed block matrix described in the [parent note](../README.md). It permutes rows and columns together to shorten the boundary of a sweep, which leaves permutation parity invariant. Occupied columns give the inversion count for each next choice. Both positive and negative totals must agree with the cycle calculation on every graph. This cross-check concerns the two totals over all support sizes. The pairing verification itself is performed separately for every support size.

The search uses a spanning-tree encoding to find pairs quickly. The verifier checks the directed edges, including cancellations in both orientations. Every negative term must receive twice its weight and every positive term must stay within its capacity. The integer calculation checks for overflow. Ledgers are verified in memory and regenerated on replay. The files here store the source, fixed input digests and summary transcripts.

## Reproduction

Use Python 3.10 or later with assertions enabled, Bash, GNU coreutils and a C++20 compiler. The recorded run used GCC 14.2. The three parts together used about 8.5 CPU hours for the spectral check. A smaller check through order eight runs the same new checker against the earlier results.

Run from this directory in a local copy of the repository. Output paths below use a fresh working directory.

```bash
set -euo pipefail
src=$PWD
mkdir run-twelve
cd run-twelve
python3 "$src/../shapes.py" 12 catalog > catalogue.txt
diff "$src/catalogue.txt" catalogue.txt
g++ -O3 -std=c++20 "$src/fixed.cpp" -o fixed
g++ -O3 -std=c++20 -march=native "$src/permute.cpp" -o check
for i in {1..8}
do
    printf 'order %s ' "$i"
    ./check < "catalog/order$i.txt"
done > replay-small.txt
diff "$src/replay-small.txt" replay-small.txt
for i in {1..11}
do
    ./fixed "$i" < "catalog/order$i.txt"
done > fixed1-11.txt
diff "$src/fixed1-11.txt" fixed1-11.txt
./fixed 12 < catalog/order12.txt > fixed12.txt
diff "$src/fixed12.txt" fixed12.txt
split -n r/3 -d -a 1 catalog/order12.txt part
cp "$src/digests.txt" .
sha256sum -c digests.txt
pids=()
for i in 0 1 2
do
    ./check < "part$i" > "proof$i.txt" 2> "progress$i.log" &
    pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid"; done
python3 "$src/totals.py" > totals.txt
diff "$src/totals.txt" totals.txt
```

[totals.py](totals.py) reads all three parts in interleaved order and compares every row to the unsplit list. The three inputs contain 223,195, 223,195 and 223,194 shapes. The [first](proof0.txt), [second](proof1.txt) and [third](proof2.txt) transcripts record successful checks on all of them. A failed search would be inconclusive.

The [project submission](https://github.com/lefttosolve2/open-math-agents/pull/380794) was prepared through ten cells. This extension uses the same mathematical condition. See the [parent note](../README.md) for limitations, references and credit to nlhoahiep, damred, SirMacke and derek1403. Additional checks by bigdog69-lab with OpenAI Codex, 27 December 2026.


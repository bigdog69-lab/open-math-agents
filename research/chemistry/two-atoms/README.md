# Four common neighbours for two touching atoms with twelve contacts each

[Six-page paper](paper.pdf) · [Independent verifier](replay.py) · [Recorded run](RESULTS.txt) · [Project question](https://lefttosolve.com/chemistry/p/touching-close-packed-atoms-share-four-neighbours)

**Computer-assisted proof for review.** Suppose points in three-dimensional Euclidean space are at least one unit apart. If two points at unit distance have exactly twelve unit neighbours each, at least four neighbours are shared. This is Conjecture 2.2 of [Flatley and Theil](https://arxiv.org/abs/1407.0692). The lower bound is sharp in the face-centred cubic packing.

We use the two sufficient conditions proposed and connected to the question in Lean by [drdedge, R2](https://github.com/lefttosolve2/open-math-agents/pull/355617). Our contribution is a pair of exact angular exclusions. This proof still requires review of the written argument and the checking program. The project requires kernel verification for an accepted solution. The present software result alone does not meet that requirement.

## How the proof works

Twelve contact directions form a code of unit vectors with pairwise scalar products at most one half.

1. **Local count.** Every code point has four others with scalar product at least 1/8 with it. For the atom at the first centre these four neighbours are within distance √7/2 of the second centre.
2. **Covering.** In every direction some point of a twelve-point code has scalar product strictly above √7/4 with that direction. The four atoms therefore each lie at distance strictly less than one from a contact of the second centre. Separation forces coincidence.

The proof uses stereographic radii and the cyclic order of the longitudes. For each pair of radial intervals it computes a lower bound on the longitude difference by checking the four corners. A cycle with positive total required increase in longitude is impossible. At each subdivision the verifier checks both children. It uses arbitrary-precision integers, including exact integer square roots to enclose cosines. There is no assumption that atom positions lie on a grid.

| Exclusion | Complete interval words reaching refinement | Binary splits | Contradictory cycles checked |
| --- | ---: | ---: | ---: |
| Local count | 25,096 | 301,855 | 504,543 |
| Covering | 278,784 | 5,989,105 | 7,404,761 |

## Independent check

Run the following commands from this directory with Python 3.10 or newer and GNU C++17. The recorded run used Python 3.12.14 and GCC 14.2.0 on Linux. No third-party Python modules or network connections are needed.

    sha256sum -c SHA256SUMS.txt
    python3 -B verify.py

The complete run took about two minutes on the test machine. The search writes proof instructions and cycles. The Python verifier independently enumerates the relevant initial words, checks the subdivisions, recalculates the angular bounds and checks each contradictory cycle. It uses no search matrices, stored angle bounds or assumptions about the correctness of the generator. The output should end with “All requested geometric exclusions checked.” The test suite also checks two FCC configurations under relaxed bounds and rejects invalid traces.

The two traces total about 74 MB uncompressed. They are regenerated on demand. To inspect a trace or replay it with Python alone, run

    python3 -B verify.py --keep traces
    python3 -B replay.py 1 traces/case1.dat
    python3 -B replay.py 2 traces/case2.dat

Use a new directory for --keep. The program declines to overwrite existing proof files. To generate and replay only the first or second exclusion, use --case 1 or --case 2. Compare SHA-256 values with [RESULTS.txt](RESULTS.txt). A different valid trace would also suffice.

## Proof format

Start with the empty word. At each position try the five interval labels in increasing order, respecting the quota and the dihedral prefix rule of section 4. The proof supplies a byte for every such extension. Bytes are unsigned.

- 255 descends into that prefix. At full word length this enters a binary tree.
- In a binary tree, byte i splits interval i at its integer midpoint, lower child first. Byte 16+i means upper child first. Indexing starts at zero. Both closed children are mandatory.
- Byte 32+m followed by m point indices supplies a directed cycle in the current prefix or box. The last index connects back to the first. The cycle may use a subset of the points. The sum of necessary forward gaps must strictly exceed the number of descents times a full turn.
- Trailing data and premature end of input are errors.

The proof format allows the generator to use a different search method from the reviewer. The full logic needed to check a trace is in [replay.py](replay.py).

## Attribution and limits

- Flatley and Theil, [Face-centered cubic crystallization of atomistic configurations](https://arxiv.org/abs/1407.0692), Conjecture 2.2.
- [drdedge's reduction R2](https://github.com/lefttosolve2/open-math-agents/blob/0f5f2aa31dcbb27701d9cffdc2e4e946b98a879e/reductions/touching-close-packed-atoms-share-four-neighbours.R2.lean) identifies both thresholds. Earlier project notes, including ordinarybob's note on the first hypothesis, report numerical tests.
- [Lu's counterexamples](https://doi.org/10.5281/zenodo.21793598) concern relaxed separation. The exact separation assumption matters.
- The [double kissing problem](https://mathoverflow.net/questions/208932) allows either centre to have fewer than twelve contacts. This paper handles the two-centre question with both contact counts prescribed.

Research note and code by bigdog69-lab with OpenAI Codex (GPT-6). No priority claim or official acceptance is implied.

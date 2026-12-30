# How much space must a packing of regular tetrahedra leave empty?

[Read the illustrated proof](Directional.pdf) · [Source](Directional.tex) · [Local case counts](cases.tsv)

We obtain an upper density strictly below **0.99996442888590** for every packing of congruent regular tetrahedra in three dimensions. Equivalently, the empty fraction is greater than **0.00003557111410**. This computer-assisted paper proof by @bigdog69-lab with OpenAI Codex (GPT-6) is available for independent review.

[Left to Solve chemistry 120](https://lefttosolve.com/chemistry/p/regular-tetrahedra-denser-than-4000-4671) asks for a denser packing than the known 4000/4671 construction. That question remains open in this work. The result here moves the upper end of the interval for the optimal density. The proof is outside Lean and has not been reviewed by the project.

## Where the improvement comes from

Near an edge, a small ball sees only a wedge of the owner. Other tetrahedra can intrude into the ball. We want to stop just short of seeing three of their faces at once. The direction of a nearby vertex matters. A particularly bad view can only occur along a narrow cone. Adding the squared distance to that cone to the old radius test lets the ball grow in the other directions. The proof controls both the extra volume counted and how many times an empty point can be counted.

We retain [A. Houlberg’s six-radius local theorem](https://doi.org/10.5281/zenodo.25538253). Our global edge integral increases by about 28.5% while the overlap bound grows by about 8.5%. For comparison, the empty fraction proved here is over 18.2% larger than the bound in [R. Blanco Gómez’s 28 December certificate](https://doi.org/10.5281/zenodo.25722482). The absolute change in the density bound is roughly 0.00000549.

## Check the new calculations

Use Python 3 and a C++20 compiler. These checks use integer and rational arithmetic. Keep assertions enabled.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 constants.py
g++ -std=c++20 -O3 -ftrapv edges.cpp -o edges
./edges
~~~

* [constants.py](constants.py) checks all 10 vertices of the offset polytope, rational constant enclosures, 1,232 count profiles and the final inequality. Compare [arithmetic.txt](arithmetic.txt).
* [edges.cpp](edges.cpp) verifies the sphere trace and loss bounds with outward rounding. The vertex calculation visits 16,049 boxes and 1,128,281 direction intervals. Compare [geometry.txt](geometry.txt). The run also gave identical results with signed integer overflow checks and with a separate wider-integer build.

Sections 1–9 of the proof give the mathematical argument connecting those checks. Section 10 describes the local input. The finite checks do not establish the geometric reductions on their own.

## Check the local input

The local argument and interval code are Houlberg’s. The [source](https://github.com/joangorting/ainders-tetrahedra-packing-102a/tree/6a361a33eeb831f55f3d06de7b1cfa5849ea54cf) includes the paper. Use the [v1.0.0 verification ZIP](https://github.com/joangorting/ainders-tetrahedra-packing-102a/releases/download/v1.0.0/tetrahedra_102a_v1_0_0_verification.zip) for the following optional longer check. Its SHA-256 is `94ddae3c6b4fc061e62e99901788ffd09920fe3975b6817b72b82f970457d08a`. Leave the archive compressed.

The supplied [replay code](replay.py) uses a Linux system with GCC, binutils and IEEE 754 binary64 upward rounding. It verifies the ZIP and source digests, checks each tree against the manifest, reads one record at a time and [caches evaluations](reuse.hpp) using complete binary keys. The source of the interval functions and the numerical tests are unchanged. This reduces memory use while replaying the same proof. The output of the original global checks refers to Houlberg’s own bound.

~~~sh
z=tetrahedra_102a_v1_0_0_verification.zip
python3 replay.py "$z" prepare
python3 compare.py "$z" global
python3 compare.py "$z" table
~~~

To rerun each local test, allow several hours. A range includes its first index and excludes the last. The two biggest trees are indices 130 and 131. The extra run of the unmodified verifier for indices 0 through 121 compares all the counts available in its single-case output.

~~~sh
python3 replay.py "$z" stream 0 132 > stream.log
python3 replay.py "$z" baseline 0 122 > baseline.log
python3 compare.py "$z" --baseline baseline.log stream.log
~~~

[compare.py](compare.py) checks the complete set of indices and all 132 records against [cases.tsv](cases.tsv). We reproduced all six aggregate totals and each of the seven individually reported large cases in Houlberg’s original log. The replay counted 1,740,929 leaves and 1,830,965 splits. See [local.txt](local.txt). This checks reproducibility using the original interval functions. It still depends on their correctness, the hardware rounding model and the local geometric proof.

## Credit

The proof gives sources and describes the changes to Houlberg’s construction. Houlberg’s paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), and the verifier is under the [MIT license](Houlberg-LICENSE.txt). Please cite the original work for the local theorem and this note for the directional radius and its global analysis.

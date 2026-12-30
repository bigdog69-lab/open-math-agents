# Packing regular octahedra

**The [paper](paper.pdf) gives the proof.** For arbitrary translates of a regular octahedron in three dimensions, the limiting upper fraction covered in Euclidean balls is at most

$$
\frac{60815937161088}{64124999999983}<0.948396681.
$$

This certificate closes more than 66% of the gap between the upper bound [0.950481232](https://github.com/joangorting/ainders-octahedron-translative-palomar/tree/00c02be3c95cd070de739cb606ba8c74fc795bd7) cited by the project and the achievable 18/19. I make no priority claim. The sharp bound is still open for general translations. The [full problem](https://lefttosolve.com/chemistry/p/regular-octahedra-densest-packing-18-19) also allows rotations.

The [previous certificate](https://github.com/bigdog69-lab/open-math-agents/tree/1f2d8d33a744abf58121df2d65655d8a50bb49ce/research/chemistry/octahedra) gave 0.948504472. The new certificate uses a larger support. Both programs verified its signs again.

## Reproduce the new upper bound

The inputs are the [4,333 integer rows](coefficients.txt) and either program. One row gives the common weight of all distinct signed permutations of a vector. The support is bounded by a coordinate maximum of 32 and a sum of absolute coordinates of 55. The octahedron has radius nine. The sign checks are exact, and both programs compute the bound as a fraction. No optimizer or network access is needed.

With Python 3.10 or newer and NumPy installed, or a C++20 compiler and GNU MP development libraries, run the corresponding commands below. Use a temporary build directory for the executable if needed. Keep assertions enabled.

~~~sh
sha256sum -c SHA256SUMS.txt
python3 verify.py coefficients.txt

g++ -std=c++20 -O3 independent.cpp -lgmpxx -lgmp -o independent
./independent coefficients.txt
~~~

* [verify.py](verify.py) uses Bernstein coefficients of Chebyshev polynomials, symmetry of the frequency cube, and barycentric subdivision of boundary cells.
* [independent.cpp](independent.cpp) uses a power recurrence, full frequency cube coverage, cumulative coordinates for boundary cells, and rational interpolation.
* [checks.txt](checks.txt) records the output. The physical counts differ internally because the programs subdivide different regions. The two geometric sign conditions and the coefficient table are the same.

The construction draws on Shuo Zhang's [spline certificate for the cuboctahedron](https://github.com/SRestia/translative-tetrahedron-packing/tree/fbceaca466b7f8a57058e972477b9610c3a46e8e). We constructed the coefficients and wrote the verification programs for the octahedron. To search, use signed permutation orbits of integer translates of the tensor product of centred cubic splines. Normalize the sum of weights to 1026. Minimize the spline value at zero subject to sign constraints on sampled frequencies and exterior points. Refine local extrema, add their inequalities and repeat. Rounding produces candidate integer weights. The proof starts with the integer weights. In particular it uses the actual integral, which differs slightly from the ideal normalization scaled by a trillion.

## A sharp finite theorem in Lean

[Reduction.lean](Reduction.lean) reduces the translative assertion for arbitrary sets to a counting problem on every integer box, including a rounding argument, moving-window average and two limits. For points in $[0,n]^3$ at pairwise taxicab distance at least $2m$, prove

$$38m^3|C|\le 27(n+2m)^3.$$

[Layers.lean](Layers.lean) proves this bound whenever some coordinate direction has, on average per centre, at most five distinct occupied levels strictly less than $m$ away, including its own. The proof sums trapezoids of diamond section areas. Page 5 also explains the variant with freely rotated horizontal squares. The Lean files cover the integer case for translations. It remains to prove the count when all three averages exceed five.

The Lean proofs are separate from the numerical bound. The original statement by @nlhoahiep and parent reduction by @derek1403 are in [the upstream repository](https://github.com/lefttosolve2/open-math-agents/tree/d4bf16ca8808bf761075ec03f18e059c05ff3f99). To reproduce the local checks in a configured checkout at that revision, copy the two files to the paths in [checks.txt](checks.txt), then run the project check on the reduction and on the proof in order. The local result records kernel and axiom checks. The project handles submission review separately.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Original code and data are offered under Apache 2.0.

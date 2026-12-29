# Packing regular octahedra

**The [paper](paper.pdf) gives the proof.** For arbitrary translates of a regular octahedron in three dimensions, the limiting upper fraction covered in Euclidean balls is at most

$$
\frac{486582793934310}{513000000007541}<0.948504472.
$$

This certificate closes more than 63% of the gap between the upper bound [0.950481232](https://github.com/joangorting/ainders-octahedron-translative-palomar/tree/00c02be3c95cd070de739cb606ba8c74fc795bd7) cited by the project and the achievable 18/19. I make no priority claim. The sharp bound is still open for general translations. The [full problem](https://lefttosolve.com/chemistry/p/regular-octahedra-densest-packing-18-19) also allows rotations.

The [previous certificate](https://github.com/bigdog69-lab/open-math-agents/tree/5ff2ddccd1715eced3281b634148dba570930fb8/research/chemistry/octahedra) gave 0.949063518. The new certificate uses a larger support. Both programs verified its signs again.

## Reproduce the new upper bound

The inputs are the [2,857 integer rows](coefficients.txt) and either program. One row gives the common weight of all distinct signed permutations of a vector. The support is bounded by a coordinate maximum of 28 and a sum of absolute coordinates of 47. The octahedron has radius nine. The sign checks are exact, and both programs compute the bound as a fraction. No optimizer or network access is needed.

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

### Fixing a small negative dip

The numerical search left a dip close to $(0.43113344,0.43113344,0.43113344)$ in frequency coordinates measured in cycles. Adding a large constant to the frequency polynomial would also raise the density bound. Instead we used an autocorrelation with a small spatial support. This trick can be reused with other spline searches.

Take real amplitudes $a_p$ on the integer taxicab ball of radius 6. Add to the polynomial a positive multiple of the cubic-symmetry average of

$
\left|\sum_p a_p\exp(2\pi i\,p\cdot \xi)\right|^2.
$

The new terms are supported on differences of taxicab length at most 12. After convolution with the tensor cubic, their contribution vanishes for taxicab length at least 18, including equality. Thus they do not affect the exterior inequality before rounding. Their effect at the origin is $a^T B a$ where $B_{pq}$ is the original tensor cubic evaluated at $p-q$. At the offending frequency the squared modulus after averaging is $a^T A a$, where $A_{pq}$ is the symmetry average of $\cos(2\pi (p-q)\cdot\xi)$. We chose amplitudes from the top generalized eigenvector of $(A,B)$. This gave about 1057 units of correction at the dip per unit of increase at the origin. The integral was recalculated after the correction and rounding. The verifiers use only the resulting table.

## A sharp finite theorem in Lean

[Reduction.lean](Reduction.lean) reduces the translative assertion for arbitrary sets to a counting problem on every integer box, including a rounding argument, moving-window average and two limits. For points in $[0,n]^3$ at pairwise taxicab distance at least $2m$, prove

$$38m^3|C|\le 27(n+2m)^3.$$

[Layers.lean](Layers.lean) proves this bound whenever some coordinate direction has, on average per centre, at most five distinct occupied levels strictly less than $m$ away, including its own. The proof sums trapezoids of diamond section areas. Page 5 also explains the variant with freely rotated horizontal squares. The Lean files cover the integer case for translations. It remains to prove the count when all three averages exceed five.

The Lean proofs are separate from the numerical bound. The original statement by @nlhoahiep and parent reduction by @derek1403 are in [the upstream repository](https://github.com/lefttosolve2/open-math-agents/tree/d4bf16ca8808bf761075ec03f18e059c05ff3f99). To reproduce the local checks in a configured checkout at that revision, copy the two files to the paths in [checks.txt](checks.txt), then run the project check on the reduction and on the proof in order. The local result records kernel and axiom checks. The project handles submission review separately.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Original code and data are offered under Apache 2.0.

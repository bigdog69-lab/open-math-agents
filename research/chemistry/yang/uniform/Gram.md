# Auditing the fast Gram check

This is a second implementation of the last matrix test in [raygram.py](../rays/raygram.py). It reduces memory at higher particle counts. The two programs may choose different subdivisions. All decisions that imply strict positivity are checked with integers.

The [general argument](../TwentyTwoParticles.md#6-a-quantitative-certificate-on-a-compact-interval) needs a lower bound of $\gamma=2^{-L}$ for the smallest singular value of the augmented map at every point of $[0,1]$. Let its size be $n\times r$. The integer coefficient matrices produced by the verifier have absorbed their Bernstein binomials and have a common denominator.

## The polynomial to check

[compact_gram](compact.py) first recovers the Bernstein controls and rounds each entry down to a multiple of $1/S$. The driver [quick.py](quick.py) uses $S=2^{29}$ whenever $nr(8\cdot2^L)^2<S^2$ and otherwise checks this inequality with $S=2^{32}$. The operator norm error is at most the Frobenius error $\sqrt{nr}/S<\gamma/8$ at every point, by convexity. It suffices to prove a lower bound of $9\gamma/8$ for the rounded map.

Denote its degree by $m$. If $W_i$ is the rounded control times $S\binom mi$, the degree $k=2m$ Gram polynomial has Bernstein control

$$
G_a=\frac{1}{S^2\binom{k}{a}}\sum_{i+j=a}W_iW_j^t.
$$

The code computes the products for $i<j$, adds the transpose, then adds the middle square when $a$ is even. It puts the results over a common denominator and retains each upper triangle. The conversion up to this point is exact.

## A bound per entry for the last test

Fix one unit to mean $2^{-80}$. Each entry of $G_a$ is rounded down to an integer number of units. At a bisection [triangle.cpp](triangle.cpp) uses the de Casteljau triangle, truncating each average toward zero. An average preserves a common bound on the propagated errors and one truncation adds at most one unit. Thus the stored symmetric control $C$ at depth $d$, interpreted in units, differs from the corresponding exact subdivided control by at most $1+kd$ units per entry.

For a proposed lower triangular matrix $H$, split each entry as

$$
H_{ij}=2^{-66}(2^{52}a_{ij}+b_{ij}).
$$

Here $a,b$ are integers. When computing the Gram matrix of $H$ in the same units, the dot product of two rows with parts $(a,b)$ and $(c,e)$ is

$$
2^{52}(a\cdot c)+a\cdot e+b\cdot c+2^{-52}(b\cdot e).
$$

Only the last term is rounded, once, at a cost of at most one unit. Write $D$ for the stored integer difference of the two Gram matrices. The direct test uses $H=0$. Both tests require, for every row,

$$
D_{ii}>81\cdot 2^{74-2L}+\sum_{j\ne i}|D_{ij}|+n(2+kd).
$$

The last term covers all errors in that row. The first term is $(9\gamma/8)^2$ in units. Strict diagonal dominance proves the exact control exceeds $(9\gamma/8)^2 I+HH^t$. Passing from controls to values on each leaf is a convex combination. The recursive check visits both children whenever a parent fails. A depth or storage limit results in a failed check.

## Integer size and replay

The C++ implementation requires little-endian two's-complement 128-bit signed integers. It checks $1\le n\le2048$, $1\le k\le96$, $0\le d\le12$, $0\le L\le36$, $|C_{ij}|<2^{117}$, $|a|<2^{30}$ and $|b|<2^{53}$. The four terms in the dot product have absolute sums before the power-of-two scalings bounded by $2^{71},2^{94},2^{94},2^{117}$. Thus each scaled difference has magnitude below $2^{124}$. In the factored test the off-diagonal sum saturates at $2^{124}$, which already precludes acceptance. In the direct test each off-diagonal magnitude is required to be below $2^{115}$, giving total below $2^{126}$. The comments in the source give the intermediate bounds. No compiler option allowing signed wraparound is required.

Floating point only suggests a factor. One attempt starts from Cholesky after a slightly larger diagonal subtraction. Additional attempts use the integer residual to propose corrections. The only success paths are the direct inequality or its factored version. NumPy need not reproduce the same factor on different computers.

From the Yang directory, with NumPy and python-flint installed and assertions enabled,

~~~sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
g++ -std=c++17 -O3 -Wall -Wextra -fPIC -shared uniform/triangle.cpp -o uniform/libtri.so
python3 uniform/quick.py uniform/11-13.json.gz
~~~

For an independent replay of the matrix test with arbitrary-precision integers and no local C++ build, use `python3 uniform/compact.py uniform/11-13.json.gz`. This driver uses the finer grid and retains the Bernstein controls as exact rationals during every subdivision. It may be considerably slower. The two routes share the symbolic verification, weight check and initial construction of the Gram polynomial.

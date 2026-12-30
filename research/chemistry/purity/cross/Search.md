# Finding the weights

The proof uses only the integer records. This document describes how we found them. The [search code](search.py) uses floating-point numbers and is optional.

From this directory, in a Linux environment with Python 3.10 or newer, NumPy, SciPy and threadpoolctl, run

~~~sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 search.py 2 5 34 48
python3 -I verify.py generated/*.json.gz
~~~

Replace the four numbers by the desired half sizes. For the whole range use `$(seq 2 100)`. Later records can take a few minutes each. The search creates intermediate NumPy files and saves certificates in `generated/`. It skips existing certificates. Rounding, iteration counts and the particular feasible point found can depend on the platform. Both checkers are independent of those details.

## Why the affine projection is inexpensive

Use the centered coordinates $V$ and remove the normalization coordinate, which is zero. Replace each scalar coordinate by a variable scaled by the square root of the number of its occurrences, counting an off-diagonal occurrence twice. Use the Euclidean coordinates for symmetric matrices in which off-diagonal entries are multiplied by $\sqrt 2$. Expanding the scalar coordinates into their occurrences, with signs, is now an isometry. The orthogonal transforms in Section 4 of the [proof](README.md) preserve that property. The identically zero rows from complementation can be dropped.

For $j=m$, rotate the labels by an orthonormal basis whose first vector is constant, using the Helmert contrasts for its other columns. Keep the matrix on the contrasts. Drop the other entries, those involving the constant vector. Stack all the kept maps into $M$ and the dropped entries into $W$. Thus

$$
 M^\mathsf{T} M + W^\mathsf{T} W = I .
$$

Section 6 shows that $M$ is injective. Its kernel would give zero on every test, hence zero on every coordinate. Thus $W W^\mathsf{T}$ has norm below one. To project a weight vector $y$ onto the affine space $M^\mathsf{T} y=b$ use

$$
 y+M\left(I+W^\mathsf{T}(I-W W^\mathsf{T})^{-1} W\right)
 (b-M^\mathsf{T} y).
$$

Here $b$ gives the functional $(1-f_k)-(1-f_1)/16$ in the scaled coordinates. The matrix being inverted has only one row per label per total $t$. There is no need to form a dense matrix on the table coordinates.

## Making an integer record

Apply relaxed Douglas–Rachford iteration to the affine space and the product of cones of positive semidefinite matrices shifted by a small positive margin. The second projection clips the eigenvalues of blocks of orders one, two or three. We seek any point with a positive margin. We did not try to optimize the stability constant.

Return to the nonorthogonal differences of Section 5, round the weights at scale $2^{112}$, and evaluate the integer residual. When it is too large, use the linear elimination from Section 6 in reverse to move the residual into small changes of the matrix weights. In particular a coefficient on the missing level for two positive labels can be passed to the three entries involving label zero. Those entries pass in turn to earlier table coordinates, terminating at the normalization coordinate. Round the changes and recheck. Only a successful exact check produces a record.

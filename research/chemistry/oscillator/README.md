# A uniform 21-state oscillator with only 22 links

A driven cycle with a single reversible path answers the [Left to Solve question on uniform oscillators with fewer than 32 states](https://lefttosolve.com/chemistry/p/dissipation-coherence-uniform-fewer-32-states). It has integer jump rates and

$$
0.9998298447 < R=\frac{\sigma\gamma}{\omega^2}<0.9998298448 .
$$

The two slowest nonstationary modes are a simple conjugate pair with $\omega>\gamma$. All states have probability $1/21$. The example is intended to make the structure and the exact verification easy to inspect. [Cyrus White](https://github.com/whiteshade15/uniform-oscillator-20) gives a smaller example with 20 states and 25 links. The minimum number of states remains open.

![Driven edges of a fourteen-state cycle and the eight reversible edges between opposite vertices](network.svg)

## Check the answer

The answer file [rates21.json](rates21.json) is a 21 by 21 matrix of nonnegative integer jump rates, with row index the source, column index the destination and zeros on the diagonal. Download this directory and run

~~~sh
python3 -I -S verify.py rates21.json discs21.json
~~~

The [verifier](verify.py) uses just the Python 3 standard library. It derives the characteristic polynomial from the matrix, certifies every root, checks the gap to the other modes and bounds the entropy using fractions. The [disc centers](discs21.json) are hints checked from scratch. Neither floating-point arithmetic nor an external solver enters the verdict.

The certified enclosures, rounded outwards, are

| Quantity | Lower endpoint | Upper endpoint |
|---|---:|---:|
| $\gamma$ | 9.8651166898 | 9.8651166899 |
| $\omega$ | 9.8797634929 | 9.8797634931 |
| $\sigma$ | 9.8927484532 | 9.8927484533 |
| $R$ | 0.9998298447 | 0.9998298448 |

Every other nonzero eigenvalue has real part at most $-\gamma-0.003121866363$.

## Construction

On vertices $0,\ldots,13$ put a cycle. On the edge from $i$ to $i+1$ modulo 14 take forward rate $b_i+23$ and backward rate $b_i$, where the seven numbers

$$
55,\quad 28,\quad 18,\quad 14,\quad 18,\quad 28,\quad 55
$$

repeat twice. Connect the opposite vertices 0 and 7 along the path $0,14,15,16,17,18,19,20,7$. In either direction the successive rates are

$$
38,\quad 99,\quad 177,\quad 218,\quad 218,\quad 177,\quad 99,\quad 38.
$$

These are all the links. For the generator $Q$, replace the diagonal by the negative row sums. The forward excess 23 is constant along the cycle, and each edge of the added path is symmetric. Hence the net rate out of each vertex equals the total rate into it. This proves that $Q$ has column sums zero. Connected two-way support gives irreducibility and uniqueness of the uniform stationary law.

Only the cycle contributes to entropy production. Summing both directions on each edge gives

$$
\sigma=\frac{46}{21}\left(2\log\frac{78}{55}
+2\log\frac{51}{28}+2\log\frac{41}{18}+\log\frac{37}{14}\right).
$$

The seven additional vertices change the spectrum and spread the stationary probability over 21 states. They carry no stationary current. This separates the role of the path in the spectral calculation from the entropy generated on the cycle.

## Proof of the numerical inequalities

Let $P(z)=\det(zI-Q)$ and $n=21$. The verifier uses Newton identities on $\mathrm{tr}(Q^k)$ for $k=1,\ldots,n$. Each proposed disc has center $(a+ib)/D$ and radius $r/D$, with $D=10^{12}$ and $r=4$. Write

$$
D^n P((a+ib+w)/D)=\sum_k c_k w^k .
$$

All $c_k$ are Gaussian integers. On every circle $|w|=r$ the verifier proves

$$
r\max(|\operatorname{Re}c_1|,|\operatorname{Im}c_1|)
>
\sum_{k\ne 1}r^k\left(|\operatorname{Re}c_k|+|\operatorname{Im}c_k|\right).
$$

Rouché's theorem, comparing with $c_1 w$, puts one root counted with multiplicity in the disc. All 21 discs are disjoint, so they exhaust the spectrum. The disc centered at zero contains the known simple zero. The next two centers are conjugates, and the verifier separates both their real parts from every remaining disc.

For $u\ge v>0$, put $t=(u-v)/(u+v)$. A lower bound for $\log(u/v)$ is $2\sum_{j=0}^{23}t^{2j+1}/(2j+1)$. Adding $2t^{49}/(49(1-t^2))$ gives an upper bound by a geometric series. Substitution into the entropy sum and interval division gives the claimed strict upper bound on $R$.

## Reproduction and context

[build21.py](build21.py) regenerates the matrix from the two lists above. To regenerate the hints with a separate rigorous root calculation, install python-flint and run

~~~sh
python3 build21.py
python3 discs.py rates21.json discs21.json
python3 -I -S verify.py rates21.json discs21.json
sha256sum -c SHA256SUMS.txt
~~~

The search began with [T. Newton's coupled-ring idea](https://doi.org/10.5281/zenodo.25101246). After finding a 28-state example we saw [@dreadloop's 22-state submission](https://github.com/lefttosolve2/open-math-agents/pull/393617) and the theta graphs of [S. K. Jason](https://doi.org/10.5281/zenodo.21461547) and [@chinwas](https://github.com/lefttosolve2/open-math-agents/pull/382498) for nonuniform systems. We optimized rates on three paths with common endpoints. At lengths 7, 8 and 7 the fitted current on the length-eight path was close to zero. Setting it to zero and imposing reflection symmetry reduced the search to eight rates and a common cycle current. We rounded those to integers and verified the result independently.

We subsequently found White's [20-state preprint](https://github.com/whiteshade15/uniform-oscillator-20/blob/main/note.md). We independently checked the 20- and 22-state examples with the verifier here after multiplying all rates by a common denominator for each example. This leaves $R$ invariant. Both passed, with $R$ between 0.9896984235 and 0.9896984236 for White and between 0.9955560432 and 0.9955560433 for @dreadloop. We make no priority claim. The result concerns a mathematical Markov chain. Whether a particular chemical system realizes these rates is a separate question.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Code and data in this directory are offered under Apache 2.0.

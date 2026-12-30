# Zero flux on a six-port star

[Proof](Star.pdf) · [Source](Star.tex) · [Exact checker](verify.py) · [81 inequalities](payments.json) · [Check log](check.txt)

**Result for review.** The normalized six-port determinant of a closed four-core star has greatest real part at phase zero. The result holds for all nonnegative radial parameters and all six real phases in the [project reduction](https://github.com/lefttosolve2/open-math-agents/blob/a9c6df85dd998491e5d15dd9ac706961c9cf21ab/reductions/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.lean). It proves [this step](https://lefttosolve.com/p/benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1). Other steps remain in the [full benzenoid problem](https://lefttosolve.com/chemistry/p/benzenoid-zero-flux-minimises-huckel-energy).

The proof gives a stronger coefficientwise inequality. After bordering the matrix and pairing opposite phases, the expansion has 1,330 terms, of which 49 have negative coefficients. The attached records cover all 49 using 71 two-part and 10 three-part inequalities. No numerical eigenvalues or phase sampling enter the proof.

## Verify

Save the files together and run the following commands from their directory. The checker uses the Python 3 standard library. Leave assertions enabled.

```
sha256sum -c SHA256SUMS.txt
python3 -I verify.py
```

The checker expands the determinant using the full permutation formula. A record has the form `[d, e, c, m, w, path]`. Here `d` is the radial degree, `e` is the interpolation key, `c` is the positive integer weight, `m` lists the variables, `w` is the six-component phase vector, and `path` lists pairs of a variable subset and a signed phase vector. In the interpolated degree-seven group, key 8 denotes the endpoint at one and 0 the endpoint at zero. Other groups use key 0 and do not interpolate. The proof explains the normalization by 24 and why each update is valid. The check is independent of the optimization used to find the records.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Credit to @nlhoahiep for the statement and the reduction authors, including @mrjohnson27 and @damred. Proof, data and code offered under Apache 2.0.

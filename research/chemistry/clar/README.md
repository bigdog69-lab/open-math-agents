# When do Clar cover counts rise and then fall?

[Read the 14-page paper](Clar.pdf) · [TeX source](Clar.tex) · [Left to Solve question](https://lefttosolve.com/chemistry/p/clar-covering-polynomial-unimodal)

**Partial results for review, 1 January 2027.** A Clar cover partitions the vertices of a benzenoid into edges and entire hexagons. Write c(k) for the number of covers with k hexagons. Can the counts ever strictly decrease and then strictly increase? We restrict where a counterexample can occur. We do not resolve the question for arbitrary benzenoids.

## Families covered

* **Skew diagrams.** Put hexagons at the axial coordinates (i, −j) of a connected skew Young diagram. Filling each selected face with the same alternating triple gives a bijection with marked non-nesting rook placements. The rook matroid gives ultra log-concavity, even with an arbitrary nonnegative weight for each column of marked faces. Transposition gives the row version.
* **Long strips.** For an arbitrary poset of size s, the shifted antichain polynomial of its product with a chain of length n has log-concave coefficients if n ≥ s and 4n + 5 − 3s ≥ (s + 1)^(3/2). The proof bounds the variance in a binomially weighted distribution. This yields a finite test for every fixed pattern of regular strips in the sense of Langner and Witek.
* **Regular strips of at most 13 tiers.** Over 1,033,411 words in 259,897 symmetry classes, the calculation made 231,648,248 log-concavity comparisons. Exact enumeration below the length cutoff proves log-concavity for every length. The same conclusion holds for more tiers if each run of positive interface orders has length at most 13.
* **Hexagonal flakes.** Sort the three side lengths a ≤ b ≤ n. For ab ≤ 100 the counts are unimodal for all n. We use an earlier real-rootedness theorem when a ≤ 2. For the other 97 pairs we verify 437,344 positive forward differences, avoiding an upper cutoff on n.

## Why the stronger inequality can mislead

For a,b ≥ 3 and n = a + b − 3 we give a lower bound for the third count from the end. The ratio of the product of the outer counts to the square of the middle one in this final triple is unbounded along the diagonal. This happens on convex flakes. For example the final counts of O(8,8,13) are 47,773, 212 and 1. They decrease, even though 212² is less than 47,773. Of the 97 pairs checked, 18 had at least one failure of log-concavity in the sampled range, always after the range needed to prove unimodality.

The paper also discusses a valley that needs nonuniform cell weights and a nonreal zero inherited from a known skew board. Neither settles the unweighted question.

## How to reproduce the checks

Use Bash, a C++17 compiler, GMP with C++ bindings, Python 3.10 or later, and a 64-bit Linux environment. Keep assertions enabled. The scripts use local files only. The heaviest calculation uses about 1.1 GiB. Allow more memory for the compiler and several hours on a single core for a full run.

```bash
sha256sum -c SHA256SUMS.txt
bash reproduce.sh quick
bash reproduce.sh tops
bash reproduce.sh full
```

The full run includes the quick and top checks. The smaller commands let a reader inspect results cheaply before deciding to repeat everything. Use `bash reproduce.sh flakes` or `bash reproduce.sh tiers` to rerun one large calculation. The scripts compare regenerated outputs against the transcripts. To rebuild the PDF use `pdflatex -no-shell-escape Clar.tex` twice in a working copy with Latin Modern, TikZ, microtype, fancyhdr and the standard AMS packages.

| Files | Purpose |
|---|---|
| [strips.cpp](strips.cpp) and [strips.log](strips.log) | Enumerate colored paths, construct ideals by prefix lengths and check every needed length. |
| [boxes.cpp](boxes.cpp), [certify.py](certify.py) and [flakes.log](flakes.log) | Compute all coefficients with integer arithmetic. Check MacMahon's product, the decreasing tail and the binomial-basis certificate. |
| [direct.py](direct.py) and [direct.log](direct.log) | Independent graph counts for 3,323 skew boards and 588 strip cases, plus the weighted and nonreal examples. |
| [tops.py](tops.py) and [tops.log](tops.log) | Independent near-top counts from strict partial labelings with at most four blanks. |
| [audit.py](audit.py) and [reproduce.sh](reproduce.sh) | Transcript coverage, totals, compilation, recalculation and comparisons. |

Each strip row gives the tier count, words, symmetry orbits, largest poset size, largest length tested, total ideals, ideal covers, length tests, log-concavity comparisons and failures. A one-tier pattern needs no finite checks.

Each flake row gives a, b, row count, last tested index of the initial segment, number of difference tests and the SHA-256 digest of its coefficient rows. In this digest the numbers are lowercase hexadecimal without prefixes, separated by single spaces and ending each row with a newline. There are ab + 1 coefficients including trailing zeros. A final tuple gives the first sampled log-concavity failure (n, k and the three coefficients), or a dash if none occurs. The digest is a comparison tool. The argument relies on the exact calculations, which the scripts regenerate.

## Prior results

See the paper for the attributions and assumptions. The main inputs are [Langner and Witek](https://doi.org/10.46793/match.87-3.585L), [Chen, Dong and Tang](https://arxiv.org/abs/2609.28983), [Alexandersson and Jal](https://arxiv.org/abs/2410.00127), and [Brändén and Huh](https://arxiv.org/abs/1902.03719). [Li, Liu and Wang](https://arxiv.org/abs/1912.03680) record the original conjecture of Zhang and Zhang. Sellitto previously found a failure of log-concavity. [FormalChem](https://github.com/FormalChem/FormalChem-Research/tree/main/studies/zz-unimodality-log-concavity) gives unbounded failure for combs and reports a Lean proof of unimodality without inner vertices. We make no priority claim. Our arguments use mathematics and finite computations, with no claim of Lean verification.

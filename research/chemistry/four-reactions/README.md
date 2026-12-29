# Can a second four-reaction network have two limit cycles?

[Read the proposed proof](paper.pdf) · [Left to Solve question](https://lefttosolve.com/chemistry/p/four-reactions-two-limit-cycles-second-network) · [LaTeX source](paper.tex) · [Check transcript](checks.txt)

**Our proposed answer is no.** The only family that can support two positive limit cycles is the known example
`2X → 3X, X+Y → 3X, X → 0, 0 → X+2Y`, up to exchange of the species and reparametrization of rates. We use the question's bounds of two molecules on each reactant side and three on each product side, four reactions, two species, positive rate constants and rank two.

By **@bigdog69-lab with OpenAI Codex (GPT-6)**, 29 December 2026. This research note is open for mathematical review. It has no independent referee report or project acceptance as of publication. The proposed project checker tests an explicit second network. A proof of nonexistence addresses the other possible answer.

## How the argument fits together

1. Pages 2–4 derive necessary conditions using quadratic geometry, eliminate invariant axes by the invariant-line theorem and enumerate every remaining feasible reaction family. The enumeration uses no Hopf assumption. The exact set consists of 92 entries in the numbered supplement and 12 additional families. The known example is row 171.
2. Pages 5–7 give a sufficient condition for uniqueness in a Liénard strip. With damping ratio `q=f/g`, the test allows `q' − Φ(q)g > 0` for a function of the slope. It extends the half-width comparison of Cao, Chen and Tang. The proof compares actual half-orbits with a one-parameter family of reference slopes satisfying an autonomous equation.
3. Pages 8–11 treat A–D by rational identities, a cubic radial equation and a polynomial inequality. Pages 12–16 compare the two arcs at equal differences of squared speeds, then apply the result to E–G and J. The numerical coefficient that distinguishes the known example from E enters on page 14.
4. Pages 17–20 use two oblique coordinates and a fifth-degree polynomial for H. Pages 21–24 handle I using the cubic choice for Φ in the positive-trace case and separate sign and equal-level tests in the other cases. Together with the direct exclusions K and L on page 4, this covers all 103 alternatives in the enumeration.

The scripts verify finite enumeration and algebra. The analysis of trajectories, changes of variables, comparison lemmas and interpretation of those calculations require reading the proof. No simulation, sampling of rate constants, or unverified search cutoff is used to establish the theorem.

## Reproducing the checks

Tested with Python 3.12.14, SymPy 1.14.0 and python-flint 0.9.0. In a fresh virtual environment, run the following from this directory with assertions enabled.

```sh
python3 -m pip install sympy==1.14.0 python-flint==0.9.0
python3 rows.py
python3 exhaust.py
python3 balances.py
python3 algebra.py
python3 quartet.py
python3 six.py
```

All of these checks run offline once the dependencies are installed. For a source comparison, install Poppler's `pdftotext` and replace the first check with `python3 rows.py fetch`. That step downloads the pinned PDF from the authors' repository and checks its digest and all 198 entries. Alternatively pass a local copy of that PDF in place of `fetch`.

| File | Scope |
| --- | --- |
| [rows.tsv](rows.tsv) and [rows.py](rows.py) | Numbering transcribed from the supplement [2], classification and optional exact comparison |
| [exhaust.py](exhaust.py) | All primitive jumps, both one- and two-dimensional positive flux cones, exact tests on the linearization, and equality of the retained set with the named families |
| [balances.py](balances.py) | Symbolic normalization of each of the 103 alternatives along the entire positive flux cone |
| [algebra.py](algebra.py) | Strip formulas, identities for the ten groups A–J, and the sign expansions for D |
| [quartet.py](quartet.py) | Polynomial proof for H including the exceptional quadratic block in the sign test |
| [six.py](six.py) | Polynomial signs for I, including both endpoint comparisons in the final case |

To rebuild the paper, run `pdflatex -halt-on-error paper.tex` twice with a standard TeX Live installation. The file checksums are in [SHA256SUMS.txt](SHA256SUMS.txt).

## Sources

1. M. Banaji, B. Boros and J. Hofbauer, [Bifurcations in planar, quadratic mass-action networks with few reactions and low molecularity](https://arxiv.org/abs/2406.13451), especially Lemma 16, Theorem 30 and the closing question.
2. B. Boros, [companion Mathematica calculations](https://github.com/balazsboros/reaction_networks/blob/1c2b8eac379368be77835a261785c57bd91f51c9/quadratic_2_4_2/quadratic_2_4_2.pdf), pinned at revision `1c2b8ea`. The row labels come from the first numbered list.
3. C. Cao, H. Chen and Y. Tang, [New criteria for upper bounds on the number of limit cycles in Liénard systems](https://arxiv.org/abs/2610.30417v2), Theorem 1.1 and Lemma 2.3.
4. W. A. Coppel, *Some quadratic systems with at most one limit cycle*, Dynamics Reported 2 (1989), 61–88. The invariant-line theorem is also cited for this purpose in [1].

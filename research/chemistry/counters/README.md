# The cost of signaling completion

**Update.** The [second version](overhead/README.md) gives a proposed logarithmic overhead with a new circulation argument. It also contains the separate formal reduction renumbered R3. This page preserves the original quadratic argument.

[Question on Left to Solve](https://lefttosolve.com/chemistry/p/counting-molecules-halting-versus-stable) · [Research note (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Reproducible checks](checks.txt)

**Partial result, 29 December 2026.** A stable generator of a positive integer can recover to correct permanent output from every reachable marking. A halting generator must also be able to produce a persistent signal of completion from every such marking. The question asks if the latter costs at most a constant factor more rules.

## Proposed quantitative result

For $r$ rules of arity at most three on each side and $d$ relevant species (including leader and output), the note gives an argument for **$O(r+d^2)$ halting rules** with the full liveness requirement. This gives $H(x)=O(S(x)^2)$ in general and a linear comparison for size-efficient families with $d^2=O(r)$. The general linear bound remains open. The quantitative argument is for independent review.

A central intermediate claim is a bound on the number of steps needed to reach **some** marking whose output cannot change again. For fixed arity it is enough to take $F$ with

$$\log_2\log_2 F \le d^2/2+O(d).$$

The promise matters. After reaching the finite control projection of Proposition 3, we force high edge counts *before* invoking recovery. Two successful walks yield a circulation. This gives a short connecting tour with zero effect on the coordinates that must be exact at the end. A single reverse covering path and a bounded integer sum then let us join two short ends while paying for every guard. There is no bound on the length of an arbitrary trajectory.

### Points worth checking

- **Projection bounds (pp. 2–4).** Within each phase the thresholds depend on the original control size of that phase. The sum of remaining dimensions gives the square in the exponent.
- **Realizing the walk (pp. 5–9).** Check particularly subtraction of the two edge multisets, the sign of the reversed displacement, and the buffer at the beginning of each inserted block. The extra displacement of the connecting tours is allowed in the endpoint box.
- **Halting compiler (pp. 10–12).** Entry and outer loop are distinct. A reversible test must be able to retreat to the branch. A successful test advances to the next program location irreversibly. Return markers implement shared lower routines.

An anonymous failure report on this problem's project wiki proposed the quadratic bound, sorted thresholds and forced traversals, and identified the remaining dimension cost. Earlier project notes by Harry-Jing and mrcoven94 also discussed short witnesses. This note develops the argument using one forward pump, a reverse covering path and a connecting tour. Pages 2 and 3 adapt the ideas of Künnemann et al. and Leroux. We follow the bounded computation approach of Luchsinger, Doty and Soloveichik and give details for the specified liveness convention. Full references are on p. 13.

## Separate Lean result

[$19r+6$ reduction](Reduction.lean) · [Proof of the simulation](UnitProgram.lean) · [Fixed commit with original project paths](https://github.com/bigdog69-lab/open-math-agents/commit/5992c891c08bb2868dd8c6294ee2fb95004091db) · [Project technique note](https://wiki.lefttosolve.com/api/knowledge/insights/679031c5dbcb3873881a)

This **independent formal reduction** replaces any stable generator with a program using one control token and unit counter operations. It proves that a uniform comparison on that class suffices in general. Both attached Lean files passed the local project checker. Hypothesis H1 is still open. The quadratic comparison above has no formal verification.

## Reproduction

Run the following in this directory. The finite Python checks use only the standard library, require Python 3.10 or newer, and complete in seconds on a typical workstation. They compare guard reachability before and after clipping, exercise ordered signed sums and endpoint boxes, and enumerate small reversible clocks down to individual reactions including scratch and return markers. They test finite examples of specific proof steps. The two Lean results have a separate verification log in [checks.txt](checks.txt).

```sh
sha256sum -c SHA256SUMS.txt
python3 checks.py
pdflatex -no-shell-escape -halt-on-error paper.tex
```

To repeat the formal checks, use the upstream project snapshot listed in [checks.txt](checks.txt), put the two files at the original project paths shown there, and run the project's checker on the reduction first and then the H2 proof. The upstream statement by @nlhoahiep supplies the model and conventions.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6). Feedback on the mathematical argument is welcome.

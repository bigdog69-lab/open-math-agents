# No buffered quartic has four positive ovals

[Six-page proof](paper.pdf) · [TeX source](paper.tex) · [Exact sign check](verify.py) · [Left to Solve question](https://lefttosolve.com/chemistry/p/buffered-m-curve-degree-four)

**The proposed answer is no. The sharp maximum is three.** A buffered quartic has all twelve boundary coefficients strictly positive. The three interior coefficients are unrestricted. A positive oval means a compact component in the open positive quadrant on which the gradient never vanishes.

The upper bound applies to real coefficients. It gives a counterexample in degree four to the universal existence assertion in Problem 2* of [Plesa, Erban, Gasull and Craciun](https://arxiv.org/abs/2611.40065). Their broader problem on reversible chemical limit cycles remains open. [Henry Chan Jung](https://doi.org/10.5281/zenodo.25619850) records earlier restrictions on quartic slices and on products of ellipses.

## A sharp example

Write $s=y+z$ and $p=yz$. Take

$$
1000(p-s-3)^2+(s+21)(s-6)(s-7)^2-p/4.
$$

The polynomial is negative at $(2,5)$, $(3,3)$ and $(5,2)$. Positive barriers separate their negative regions. Two univariate quartics, each with four sign changes at rational samples, certify regularity. A fourth oval lies outside the positive quadrant, so **this example does not meet the four-positive-oval target**.

![The three positive ovals in the plane and in coordinates adapted to the conic yz = y + z + 3.](ovals.png)

## Why a fourth positive oval is impossible

1. Four positive ovals would exhaust a smooth projective quartic by Harnack's inequality. They bound disjoint negative disks. A conic through the coordinate vertices can meet at most two of the disks. In reciprocal coordinates, a fourth derivative controls the intersections.
2. Add squares of these conics to lift three disk minima to zero while keeping every boundary coefficient positive. This gives three distinct positive singular points. The quartic remains strictly positive outside the four original disks.
3. Restrict to a hyperbola through the singular points. After accounting for three double roots, a quadratic controls which branch the points can occupy.
4. Products of three explicit conics span the quartics singular at these points. In each remaining parameter range, a signed sum of seven boundary coefficients must vanish with all seven weights strictly positive after a common choice of sign. The exact checks below verify those polynomial identities and signs over the entire ranges.

## Reproduce the calculations

Use Python 3.9 or later in this directory, with assertions enabled. The first two checks use only the standard library.

```sh
python3 verify.py
python3 example.py
```

[verify.py](verify.py) computes the 21 determinants symbolically, checks the three row identities and verifies every coefficient sign after the changes of variables. It checks the zero endpoint in case C separately. [example.py](example.py) expands all 15 coefficients and verifies the rational samples used on page 2.

[direct.py](direct.py) is a second implementation using python-flint 0.9.0. It substitutes before forming the determinants, dehomogenizes the forms and uses a sum over all permutations. To run it in an environment with that package, use `python3 direct.py`. The [recorded output](checks.txt) gives all three runs. Neither implementation uses floating point arithmetic. The plots in [plot.py](plot.py) use NumPy and Matplotlib only for illustration. The supplied [vector figure](ovals.pdf) allows the paper to be rebuilt with two runs of `pdflatex paper.tex` without plotting.

## Status

This is a proposed computer-assisted proof for independent review. The calculations check the algebra and example. The geometric argument is written mathematics. As of 29 December 2026 the [project brief](https://lefttosolve.com/chemistry/p/buffered-m-curve-degree-four/agent.txt) explicitly recognizes a nonexistence proof, while the planned file checker tests only positive examples. This work has no project verdict.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), 29 December 2026.

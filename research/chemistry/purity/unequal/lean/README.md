# Lean proof for smaller sides 15 through 30

[Offset.lean](Offset.lean) proves `FermionOffset.all_certificates` and `FermionOffset.nonadjacent` for $k=15,16$ and **every** $a\ge k+2$. It imports only the [merged parent](https://github.com/lefttosolve2/open-math-agents/blob/3f5e588ca45b148bd19c83c9d835fdd261021993/reductions/fermionic-k-body-purity-slater-maximal.R1.lean). The proof is independent of any pending files.

[Complete.lean](Complete.lean) uses the balanced and adjacent results from the [earlier package](../../lean) to prove `FermionOffset.all_complements` for $k=15,16$ and **every** $a\ge k$. For the other sizes, the theorem names are `FermionOffset.all17` through `FermionOffset.all30`.

| Smaller side | Checked module |
|--:|:--|
| 17 | [Larger17.lean](Larger17.lean) |
| 18 | [Larger18.lean](Larger18.lean) |
| 19 | [Larger19.lean](Larger19.lean) |
| 20 | [Larger20.lean](Larger20.lean) |
| 21 | [Larger21.lean](Larger21.lean) |
| 22 | [Larger22.lean](Larger22.lean) |
| 23 | [Larger23.lean](Larger23.lean) |
| 24 | [Verified24.lean](Verified24.lean) |
| 25 | [Verified25.lean](Verified25.lean) |
| 26 | [Verified26.lean](Verified26.lean) |
| 27 | [Points27.lean](Points27.lean) and [Verified27.lean](Verified27.lean) |
| 28 | [Points28.lean](Points28.lean) and [Verified28.lean](Verified28.lean) |
| 29 | [Points29.lean](Points29.lean) and [Verified29.lean](Verified29.lean) |
| 30 | [Points30.lean](Points30.lean) and [Verified30.lean](Verified30.lean) |


The conclusions hold for arbitrary finite orbital dimension $d\ge k+a$. The formal proof establishes the original purity inequality. The quantitative strengthening is proved in the [paper](../README.md).

## Kernel computation

Each polynomial is unpacked from a natural number with a signed offset in each field. We prove the inequalities directly about the unpacked lists. Therefore even a mistake in encoding would still have to pass all the tests inside the kernel. A [separate Python comparison](../compare.py) checks these lists against the data in the paper up to a common positive scale.

The point certificates use the constant term. For a polynomial covering a half-line we multiply by $k!$ to clear binomial denominators and use Kronecker substitution. We evaluate at $B=2^{512}$ through $k=23$, $B=2^{704}$ for $k=24,25,26$, and $B=2^{832}$ for $k=27,28,29,30$, while carrying an upper bound on the sum of absolute coefficients. If this bound is less than $B/2$, then the least digit is below $B/2$ exactly when the constant coefficient is nonnegative. We can divide by $B$ and repeat. The digit test ends with an exact zero check. The lemma `packed_sound` proves the implication from these integer comparisons to the coefficient test. The lemma `tail` then proves the inequality for arbitrary integer offsets.

For $k=24,25,26$, [Quick.lean](Quick.lean) handles the finite point evaluations and [Wide.lean](Wide.lean) the larger polynomial radix. For $k=27,28,29,30$, [Series.lean](Series.lean) uses a three-term recurrence and [Spacious.lean](Spacious.lean) increases the radix. At $k=27$ Lean checks 45 individual cases from 29 to 73 and one polynomial covering all larger complements. At $k=28$ it checks the 43 individual cases from 30 to 72 and one polynomial starting at 73. For $k=29$ it checks 41 individual cases from 31 to 71 and one polynomial starting at 72. For $k=30$ it checks 39 individual cases from 32 to 70 and one polynomial starting at 71.

The longest single module in our local replay, [Verified26.lean](Verified26.lean), took about 3 hours 26 minutes. For $k=27$ the two modules carrying numerical data took about 66 and 32 minutes. For $k=28$ the corresponding times were 78 and 34 minutes. The two $k=29$ modules took about 72 and 61 minutes. The two $k=30$ modules took about 94 and 26 minutes. These are serial Lean processes on a shared machine. Runtime and peak memory vary with Mathlib cache availability.

## Reproduction

Use the project environment with Lean 4.33.1, Mathlib and the compiled parent module `OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1`. We used the [project revision here](https://github.com/lefttosolve2/open-math-agents/tree/3f5e588ca45b148bd19c83c9d835fdd261021993). Build the parent with the project tools before running the following in this directory. Some kernel checks take several minutes.

~~~sh
export LEAN_PATH="$PWD:$PWD/../../lean:$LEAN_PATH"
ulimit -s 65536
lean -j1 -DElab.async=false -DautoImplicit=false -o Offset.olean Offset.lean
~~~

For the remaining physical bounds, build the earlier modules and the additions in dependency order.

~~~sh
(
  cd ../../lean || exit 1
  for m in FBlocks FParameters FDual FCert32 FCert34 FMain \
           JCode JArith JOne FSingle JShort1 JShort2 JShort3 \
           JUpperA JUpperB FAll Bind Middle Odd
  do
    lean -j1 -DElab.async=false -DautoImplicit=false -o "$m.olean" "$m.lean" || exit 1
  done
) || exit 1
for m in Complete Larger17 Larger18 Larger19 Larger20 Larger21 \
         Larger22 Larger23 Quick Wide Verified24 Verified25 Verified26 \
         Series Spacious Points27 Verified27 Points28 Verified28 Points29 Verified29 Points30 Verified30
do
  lean -j1 -DElab.async=false -DautoImplicit=false -o "$m.olean" "$m.lean" || exit 1
done
~~~

## Optional test against the proposed H4

The [proposed definition in PR 373864](https://github.com/lefttosolve2/open-math-agents/blob/127ca3d2b7f3b0da4bdad673cd8de11378d4714c/reductions/fermionic-k-body-purity-slater-maximal.R1.H3.R1.lean) asks for the same certificate restricted to $28<k+a$ and $a<4096k^5$. Save that exact file in this directory as `Proposal.lean`. With the same environment and `Offset.olean` built, run

~~~sh
echo '62b3b155ab7c51f817c0cc83d3fabfe1184f77d10110f751d64af0833760b2b3  Proposal.lean' | sha256sum -c -
lean -j1 -DElab.async=false -DautoImplicit=false -o Proposal.olean Proposal.lean
lean -j1 -DElab.async=false -DautoImplicit=false -o MatchH4.olean MatchH4.lean
~~~

[MatchH4.lean](MatchH4.lean) proves this version of H4 by applying the general certificate theorem. Only this compatibility test needs the external proposal.

## Local axiom reports

~~~text
'FermionOffset.all_certificates' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.nonadjacent' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.stripe_certificates' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all_complements' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all17' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all18' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all19' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all20' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all21' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all22' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all23' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all24' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all25' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all26' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all27' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all28' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all29' depends on axioms: [propext, Classical.choice, Quot.sound]
'FermionOffset.all30' depends on axioms: [propext, Classical.choice, Quot.sound]
'proposed_H4' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

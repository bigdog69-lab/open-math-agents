import DCon.NullOne
import DCon.Higher

/-!
# The three singular cases

Here "X" on distinct even pairs includes an empty pair set, while
"X" for ipso devices requires mixed behaviour. These corollaries
spell out all the existence clauses. The preceding theorems give
slightly stronger statements.
-/
namespace Conduct
open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def EvenPair (x y : V) := x ≠ y ∧ Even (G.dist x y)

def EvenX : Prop :=
  (¬∃ x y, EvenPair G x y) ∨
    ((∃ x y, EvenPair G x y ∧ Pair (Ad G) x y) ∧
      (∃ x y, EvenPair G x y ∧ ¬ Pair (Ad G) x y))

def ICC1 : Prop :=
  G.Connected ∧ nullity (Ad G) = 1 ∧
    (∃ x y, Odd (G.dist x y)) ∧ OddI G ∧
    (∃ x y, EvenPair G x y) ∧ EvenC G ∧ ∀ x, Ipso (Ad G) x

def IXC1 : Prop :=
  G.Connected ∧ nullity (Ad G) = 1 ∧
    (∃ x y, Odd (G.dist x y)) ∧ OddI G ∧ EvenX G ∧ ∀ x, Ipso (Ad G) x

def ICX2plus : Prop :=
  G.Connected ∧ 2 ≤ nullity (Ad G) ∧
    (∃ x y, Odd (G.dist x y)) ∧ OddI G ∧
    (∃ x y, EvenPair G x y) ∧ EvenC G ∧
    (∃ x, Ipso (Ad G) x) ∧ ∃ y, ¬ Ipso (Ad G) y

theorem exclude_ICC1 : ¬ICC1 G := by
  rintro ⟨g,e,h,o,_,_,all⟩
  exact no_ICC_or_IXC g e h o.edges all

theorem exclude_IXC1 : ¬IXC1 G := by
  rintro ⟨g,e,h,o,_,all⟩
  exact no_ICC_or_IXC g e h o.edges all

theorem exclude_ICX2plus : ¬ICX2plus G := by
  rintro ⟨g,e,_,o,_,f,_,m,no⟩
  exact no (no_ICX g e o.edges f.twos m)

end Conduct

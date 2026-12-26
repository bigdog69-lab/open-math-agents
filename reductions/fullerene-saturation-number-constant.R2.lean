import OMAStatements.S_fullerene_saturation_number_constant
import Mathlib.Tactic.Linarith

-- Credit: @bigdog69-lab
/-!
# Reduce fullerene saturation to a finite set of local matching rules

Source: Andova, Kardoš and Škrekovski, arXiv 1405.2197, sections 4 and 5.
Related desk notes: @Harry-Jing (3095420, 3098672) on bounded defects
and tests by SAT, and @seionwon (3168147) on the charge identity.

On a face, W means the tail of the dart is uncovered. X means its
matching edge leaves the face. A W receives one unit from this face
if either neighbour is an X. This is q. We test two local conditions:
* each white vertex receives two units from its three incident faces,
* each hexagon pays out exactly as many units as it has X vertices.

Outside E we ask both tests to hold and the dart to see a hexagon.
The sixty pentagonal darts may all be put in E. H1 only asks that a
uniformly bounded number of dart exceptions suffice, with no size
condition on the matching. H2 converts this to a linear inequality.
The proof of H2 gives nonnegative defect at most 46 per dart and total
defect exactly 180 times the excess over n/3 - 2, so the bounded
exception reformulation also works in the other direction.
-/

namespace OMA.R_fullerene_saturation_number_constant_R2
open OMA.S_fullerene_saturation_number_constant

def H1 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rot : Fin n → Fin n → Fin n), IsFullerene G rot →
    ∃ M : Finset (Sym2 (Fin n)), IsMaximalMatching G M ∧
      ∃ E : Finset (Fin n × Fin n), E.card ≤ K ∧
        let turn := fun d : Fin n × Fin n => (d.1, rot d.1 d.2)
        let next := faceMap rot
        let prev := fun d => (turn (turn d)).swap
        let bond := fun d : Fin n × Fin n => decide (s(d.1, d.2) ∈ M)
        let W := fun d => !(bond d || bond (turn d) || bond (turn (turn d)))
        let X := fun d => bond (turn d)
        let val := fun b : Bool => if b then (1 : ℤ) else 0
        let q := fun d => val (W d && (X (prev d) || X (next d)))
        let z := fun d => val (X d) - q d
        ∀ d : Fin n × Fin n, G.Adj d.1 d.2 → d ∉ E →
          Function.minimalPeriod next d = 6 ∧
          q d + q (turn d) + q (turn (turn d)) = 2 * val (W d) ∧
          (∑ i ∈ Finset.range 6, z (next^[i] d)) = 0

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rot : Fin n → Fin n → Fin n), IsFullerene G rot →
    ∀ M : Finset (Sym2 (Fin n)), IsMaximalMatching G M →
      ∀ E : Finset (Fin n × Fin n),
        (let turn := fun d : Fin n × Fin n => (d.1, rot d.1 d.2)
         let next := faceMap rot
         let prev := fun d => (turn (turn d)).swap
         let bond := fun d : Fin n × Fin n => decide (s(d.1, d.2) ∈ M)
         let W := fun d => !(bond d || bond (turn d) || bond (turn (turn d)))
         let X := fun d => bond (turn d)
         let val := fun b : Bool => if b then (1 : ℤ) else 0
         let q := fun d => val (W d && (X (prev d) || X (next d)))
         let z := fun d => val (X d) - q d
         ∀ d : Fin n × Fin n, G.Adj d.1 d.2 → d ∉ E →
           Function.minimalPeriod next d = 6 ∧
           q d + q (turn d) + q (turn (turn d)) = 2 * val (W d) ∧
           (∑ i ∈ Finset.range 6, z (next^[i] d)) = 0) →
        180 * M.card + 360 ≤ 60 * n + 46 * E.card

theorem main : H1 → H2 → type_of% @OMA.S_fullerene_saturation_number_constant.main := by
  rintro ⟨K,a⟩ b
  refine ⟨46 * (K : ℝ) / 180 - 2, ?_⟩
  intro n G _ rot h
  obtain ⟨M,m,E,ek,c⟩ := a n G rot h
  have z := b n G rot h M m E c
  refine ⟨M,m,?_⟩
  have k : 180 * (M.card : ℝ) + 360 ≤ 60 * n + 46 * K := by
    exact_mod_cast (show 180 * M.card + 360 ≤ 60 * n + 46 * K by omega)
  linarith

end OMA.R_fullerene_saturation_number_constant_R2

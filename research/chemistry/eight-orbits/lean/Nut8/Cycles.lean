import Nut8.Graph
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# From an arbitrary permutation to cyclic coordinates

For a permutation of a finite set, specifying 8m vertices and
minimal period m at each vertex says precisely that there are
eight cycles, each of length m. The quotient below includes fixed
points as cycles of length one.
-/
namespace EightOrbits
open Function Equiv.Perm
noncomputable section

variable {V : Type} [Fintype V] {m : ℕ} [NeZero m]

theorem coordinates (g : Equiv.Perm V)
    (card : Fintype.card V = 8*m)
    (per : ∀ x, minimalPeriod g x = m) :
    ∃ e : (I × ZMod m) ≃ V, ∀ i t (r : ZMod m),
      e (i,t+r) = (⇑g)^[r.val] (e (i,t)) := by
  classical
  let s := SameCycle.setoid g
  let Q := Quotient s
  let f : Q × ZMod m → V := fun z => (⇑g)^[z.2.val] z.1.out
  have fp (q : Q) (t : ZMod m) : Quotient.mk s (f (q,t)) = q := by
    refine Eq.trans ?_ q.out_eq
    apply Quotient.sound
    change g.SameCycle ((⇑g)^[t.val] q.out) q.out
    rw [← Equiv.Perm.coe_pow,sameCycle_pow_left]
  have inj : Injective f := by
    rintro ⟨q,t⟩ ⟨r,u⟩ he
    have hqr : q = r := (fp q t).symm.trans ((congrArg (Quotient.mk s) he).trans (fp r u))
    subst r
    have ht : t.val < minimalPeriod g q.out := by rw [per]; exact t.val_lt
    have hu : u.val < minimalPeriod g q.out := by rw [per]; exact u.val_lt
    have eq := (iterate_eq_iterate_iff_of_lt_minimalPeriod ht hu).mp he
    rw [ZMod.val_injective m eq]
  have surj : Surjective f := by
    intro x
    let q := Quotient.mk s x
    have he : g.SameCycle q.out x := Quotient.mk_out x
    obtain ⟨n,hn⟩ := he.exists_nat_pow_eq
    refine ⟨(q,(n : ZMod m)),?_⟩
    change (⇑g)^[(n : ZMod m).val] q.out = x
    rw [Equiv.Perm.coe_pow] at hn
    rw [ZMod.val_natCast, ← per q.out, iterate_mod_minimalPeriod_eq, hn]
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, ZMod.card, card] at hcard
  have hq : Fintype.card I = Fintype.card Q := by
    rw [Fintype.card_fin]
    exact (Nat.eq_of_mul_eq_mul_right (NeZero.pos m) hcard).symm
  let d := Fintype.equivOfCardEq hq
  refine ⟨(d.prodCongr (Equiv.refl (ZMod m))).trans e, fun i t r => ?_⟩
  change (⇑g)^[(t+r).val] (d i).out = (⇑g)^[r.val] ((⇑g)^[t.val] (d i).out)
  have hp := isPeriodicPt_minimalPeriod g (d i).out
  rw [per] at hp
  rw [ZMod.val_add, hp.iterate_mod_apply,
    add_comm, iterate_add_apply]

end
end EightOrbits

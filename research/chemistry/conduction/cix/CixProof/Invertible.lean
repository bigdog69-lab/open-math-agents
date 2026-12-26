import DCon

/-! # Nonsingular graphs and parity of the inverse support -/
namespace Conduct
open Matrix SimpleGraph Polynomial Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def invLayer (A : Mat V) := -(A.charpoly.coeff 0)⁻¹ • layer A 0

variable {A : Mat V}
theorem inverse (he : nullity A = 0) : A * invLayer A = 1 := by
  have hs := leading A
  rw [he] at hs
  rw [invLayer,Matrix.mul_smul,bottom,neg_smul,smul_neg,neg_neg,inv_smul_smul₀ hs.2]

theorem inverse_ipso (he : nullity A = 0) (i : V) :
    Ipso A i ↔ invLayer A i i ≠ 0 := by
  have hs := leading A
  rw [he] at hs
  have h := leading (cut A i)
  rw [delete_one] at h
  rw [Ipso,he,invLayer,Matrix.smul_apply,smul_eq_mul,mul_ne_zero_iff,
    and_iff_right (neg_ne_zero.mpr (inv_ne_zero hs.2))]
  constructor
  · intro h0
    rw [Nat.eq_zero_of_le_zero h0] at h
    exact h.2
  intro ne
  by_contra! lt
  exact ne (h.1 _ lt)

theorem inverse_pair (ha : A.IsSymm) (he : nullity A = 0) {i j : V} (hij : i ≠ j) :
    Pair A i j ↔ invLayer A i j ≠ 0 := by
  have hs := leading A
  rw [he] at hs
  have low (p : Poly) : Low p 0 := by intro _ h; omega
  rw [pair_iff hij,offCore hs (low _) (low _) (low _) (device_eq ha hij),
     invLayer,Matrix.smul_apply,smul_eq_mul,mul_ne_zero_iff,
     and_iff_right (neg_ne_zero.mpr (inv_ne_zero hs.2))]
  rfl

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def CIX0 : Prop :=
  G.Connected ∧ nullity (Ad G) = 0 ∧
  (∃ x y, Odd (G.dist x y)) ∧ (∀ i j, Odd (G.dist i j) → Pair (Ad G) i j) ∧
  (∃ x y, EvenPair G x y) ∧ (∀ i j, EvenPair G i j → ¬ Pair (Ad G) i j) ∧
  (∃ x, Ipso (Ad G) x) ∧ ∃ y, ¬ Ipso (Ad G) y

structure LocalPattern (B : Mat V) : Prop where
  symm : B.IsSymm
  eq : Ad G * B = 1
  edge : ∀ i j, G.Adj i j → B i j ≠ 0
  two : ∀ i j z, i ≠ j → G.Adj i z → G.Adj j z → ¬ G.Adj i j → B i j = 0

variable {G}

theorem CIX0.data (e : CIX0 G) :
    ∃ B, LocalPattern G B ∧ ∃ i j, G.Adj i j ∧ B i i = 0 ∧ B j j ≠ 0 := by
  obtain ⟨g,h,_,oc,_,ei,⟨x,hx⟩,⟨y,hy⟩⟩ := e
  let B := invLayer (Ad G)
  have ha : (Ad G).IsSymm := G.isSymm_adjMatrix
  refine ⟨B,⟨?_,inverse h,?_,?_⟩,?_⟩
  · change Bᵀ = B
    unfold B
    rw [invLayer,transpose_smul,(symLayer ha 0).eq]
  · intro i j ij
    exact (inverse_pair ha h ij.ne).mp (oc i j (by rw [dist_eq_one_iff_adj.mpr ij];exact ⟨0,rfl⟩))
  · intro i j z ne iz jz no
    have hle : G.dist i j ≤ G.dist i z + G.dist z j := g.dist_triangle
    rw [dist_eq_one_iff_adj.mpr iz,dist_eq_one_iff_adj.mpr jz.symm] at hle
    have h₀ := g.dist_eq_zero_iff.ne.mpr ne
    have h₁ := dist_eq_one_iff_adj.not.mpr no
    by_contra bad
    exact ei i j ⟨ne,by rw [show G.dist i j = 2 by omega]; exact ⟨1,rfl⟩⟩
      ((inverse_pair ha h ne).mpr bad)
  · by_contra! no
    have y0 : B y y = 0 := by
      by_contra hm
      exact hy ((inverse_ipso h y).mpr hm)
    have step : ∀ i j, B i i = 0 → G.Adj i j → B j j = 0 := fun i j h0 e => no i j e h0
    exact (inverse_ipso h x).mp hx (propagate g y0 step x)
end
end Conduct

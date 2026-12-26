import DCon.Vanish
import DCon.ShortPaths

/-! # ICC and IXC are impossible at nullity one. -/
namespace Conduct
open Matrix SimpleGraph Polynomial
variable {V : Type} [Fintype V] [DecidableEq V]

theorem rank_one_link {A : Mat V} (ha : A.IsSymm) (e : nullity A = 1)
    {i j : V} (hi : layer A 0 i i ≠ 0) (hj : layer A 0 j j ≠ 0) :
    Linked (layer A 0) i j := by
  by_cases hij : i = j
  · subst j; exact linked_self _ _
  have hs := leading A
  rw [e] at hs
  have r := resolves (k:=0) ha hs
  apply r.linked hi hj
  have h := congrArg (fun p : Poly => p.coeff 0) (device_eq ha hij)
  have coeff_mul_zero (u v : Poly) : (u*v).coeff 0 = u.coeff 0 * v.coeff 0 :=
    Low.coeff_mul (k:=0) (l:=0) (by intro n hn; omega) (by intro n hn; omega)
  simp only [coeff_mul_zero,coeff_sub,hs.1 0 (by decide),zero_mul] at h
  exact (sub_eq_zero.mp h.symm).symm

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- With an edge and nullity one, insulating at all edges already
precludes universal ipso conduction. No constraint on other pairs is used. -/
theorem fail_ipso (e : nullity (Ad G) = 1) (o : EdgeI G)
    {x y : V} (ex : G.Adj x y) : ∃ n, ¬ Ipso (Ad G) n := by
  let P := layer (Ad G) 0
  let Q := layer (Ad G) 1
  have ha : (Ad G).IsSymm := G.isSymm_adjMatrix
  have s : Rules (Ad G) P Q := rules (k:=0) ha e
  have hs := leading (Ad G)
  rw [e] at hs
  have r : Resolves (Ad G) P Q _ := resolves (k:=0) ha hs
  have no : ∀ i j, P i i ≠ 0 → P j j ≠ 0 → ¬ G.Adj i j :=
    fun _ _ hi hj h => s.no_link o hi hj h (rank_one_link ha e hi hj)
  have hc : ∀ i j, P i i ≠ 0 → P j j ≠ 0 → Ad G i j = 0 := by
    intro i j hi hj
    rw [Ad,adjMatrix_apply,if_neg (no i j hi hj)]
  have hn : ∀ i j, P i i = 0 → P j j = 0 → Ad G i j ≠ 0 → Q j i = 0 := by
    intro i j hi hj h
    have hij : G.Adj i j := by
      by_contra hh
      exact h (by rw [Ad,adjMatrix_apply,if_neg hh])
    exact s.silent o hj hi hij.symm
  have hw := r.outer_zero hc hn
  have outside : ∃ n, P n n = 0 := by
    by_contra! hall
    exact no x y (hall x) (hall y) ex
  obtain ⟨n,hn⟩ := outside
  have hq : Q n n = 0 := by
    have hh := congrArg (fun M : Mat V => M n n) hw
    simpa [outerBlock,hn] using hh
  exact ⟨n,by rw [s.ipso]; simp [hn,hq]⟩

/-- Both ICC and IXC require an odd pair, odd insulation, and ipso
conduction everywhere. This excludes both, including the vacuous
even-pair convention for X. -/
theorem no_ICC_or_IXC (hG : G.Connected) (e : nullity (Ad G) = 1)
    (existsOdd : ∃ x y, Odd (G.dist x y)) (o : EdgeI G) (allIpso : ∀ x, Ipso (Ad G) x) :
    False := by
  obtain ⟨x,y,hxy⟩ := existsOdd
  have ne : x ≠ y := by rintro rfl; simp at hxy
  let : Nontrivial V := ⟨x,y,ne⟩
  obtain ⟨z,hz⟩ := hG.preconnected.exists_adj_of_nontrivial x
  obtain ⟨n,hn⟩ := fail_ipso e o hz
  exact hn (allIpso n)

end Conduct

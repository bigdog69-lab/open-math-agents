import OMAReductions.R_delone_set_crystalline_kernel_conjecture_R1
import Mathlib

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6), 27 December 2026
-- Source: N. Dolbilin, Local Groups in Delone Sets, arXiv 2011.00558.

/-!
# A two-way pair or an icosahedral shell

Use a distance penalty to turn the global covering target into local
obstructions. Mark (x,y) when an exceptional rotation of the 2-cluster
at x moves y in this cluster. The cost of (x,y) for a given a is
dist x a + t * dist y x. A minimizing pair has the sharp inequality in H1.
A marked pair starts at each site outside the kernel, by covering and
local finiteness.

H1 is a geometric lemma on a marked pair satisfying this inequality.
The center and tip only have exceptional rotations of order five. Either
an equally short pair out of x is marked both ways or x has a regular
icosahedron on the sphere through y. Its coordinates are the two poles
and two opposite regular pentagons of relative height 1 / sqrt 5.
The companion Lean proof uses two short chords at a time, then matches
the orbits at the ends of a radial pair and forces an antipode.

H2 and H3 concern the two remaining configurations. Each asks for
a uniform neighborhood in which one finds a kernel site or a marked
pair short enough to improve the cost. The constants can be different.
The proof below only needs the larger constant for the minimization.
-/

namespace OMA.R_delone_set_crystalline_kernel_conjecture_R1_H2_R1

open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace

variable {X : Set E3} {r : ℝ} {A : E3 ≃ₗᵢ[ℝ] E3} {v x y a : E3}

lemma finite_part (pack : IsPackingRadius X r) (u : E3) (R : ℝ) :
    (X ∩ Metric.closedBall u R).Finite := by
  obtain ⟨t,_,ft,b⟩ := finite_cover_balls_of_compact (isCompact_closedBall u R) pack.1
  have h : (⋃ w ∈ t, X ∩ Metric.ball w r).Finite := ft.biUnion (fun w _ => (pack.2 w).finite)
  refine h.subset ?_
  rintro y ⟨p,q⟩
  obtain ⟨w,u0,e⟩ := Set.mem_iUnion₂.mp (b q)
  exact Set.mem_iUnion₂.mpr ⟨w,u0,p,e⟩

lemma limit_probe (pack : IsPackingRadius X r) (p : E3) (P : E3 → Prop)
    (find : ∀ ε : ℝ, 0 < ε → ∃ y ∈ X, P y ∧ dist y p ≤ 1+ε) :
    ∃ y ∈ X, P y ∧ dist y p ≤ 1 := by
  let S := {y ∈ X | P y ∧ dist y p ≤ 2}
  have f : S.Finite := (finite_part pack p 2).subset (fun _ h => ⟨h.1,h.2.2⟩)
  obtain ⟨x,hx,px,e⟩ := find 1 zero_lt_one
  have m : S.Nonempty := ⟨x,hx,px,by linarith⟩
  obtain ⟨y,⟨hy,py,k⟩,j⟩ := Set.exists_min_image S (fun z => dist z p) f m
  refine ⟨y,hy,py,?_⟩
  by_contra! w
  obtain ⟨z,mz,pz,dz⟩ := find ((dist y p-1)/2) (by linarith)
  have t : dist y p ≤ dist z p := j z ⟨mz,pz,by linarith⟩
  linarith

lemma first_partner (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (m : x ∈ X) (b : x ∉ kernel X 1) :
    ∃ y, x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
      ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x := by
  obtain ⟨A,h,k⟩ : ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) := by
    by_contra! e
    exact b ⟨m,e⟩
  obtain ⟨v,d⟩ : ∃ v, A v ≠ v := by
    by_contra! e
    have q : A = 1 := by ext z : 1; exact e z
    apply k
    rw [q,orderOf_one]
    simp
  let u := ‖A v-v‖⁻¹ • (A v-v)
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr d)
  have hu' (w : E3) (e : A w = w) : ⟪u,w⟫ = 0 := by
    unfold u
    rw [real_inner_smul_left,inner_sub_left,← e,A.inner_map_map,e,sub_self,mul_zero]
  have j : ∃ y ∈ X, A (y-x) ≠ y-x ∧ dist y (x+u) ≤ 1 := by
    apply limit_probe pack
    intro ε p
    obtain ⟨y,hy,n⟩ := cover (x+u+ε • u)
    rw [Metric.mem_closedBall] at n
    refine ⟨y,hy,?_,?_⟩
    · intro e
      have z := pow_le_pow_left₀ dist_nonneg n 2
      rw [add_assoc x,show u+ε • u = (1+ε) • u by rw [add_smul,one_smul],dist_eq_norm,← sub_sub,
        norm_sub_sq_real,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs,
        inner_smul_right,real_inner_comm u,hu' (y-x) e] at z
      nlinarith [sq_nonneg ‖y-x‖]
    apply (dist_triangle y (x+u+ε • u) (x+u)).trans
    apply add_le_add n
    rw [dist_comm,dist_self_add_right,norm_smul,Real.norm_eq_abs,abs_of_pos p,hu,mul_one]
  obtain ⟨y,hy,e,p⟩ := j
  refine ⟨y,m,hy,?_,A,h,k,e⟩
  have f : dist (x+u) x = 1 := by rw [dist_comm,dist_self_add_right,hu]
  linarith only [dist_triangle y (x+u) x,p,f]

lemma cannot_shorten {L t a d e : ℝ} (lo : 0 < L) (hi : L ≤ t) (ha : 0 ≤ a)
    (sharp : t*d ≤ a+t*e) (drop : a+L*e < L*d) : False := by
  have he : e < d := by
    apply lt_of_mul_lt_mul_left _ lo.le
    linarith
  linarith only [sharp,drop,mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr he.le)]

def H1 : Prop :=
  ∀ (X : Set E3) (r t : ℝ), IsPackingRadius X r → IsCoveringRadius X 1 → 10 ≤ t →
  let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  let pent (x : E3) := (∃ A ∈ localRotations X 1 x, orderOf A = 5) ∧
    ∀ A ∈ localRotations X 1 x, orderOf A ∈ ({1,2,3,4,5,6} : Set ℕ)
  ∀ x y, mark x y → (∀ z ∈ X, dist z x ≤ 2 → z ∉ kernel X 1) →
  (∀ u v, mark u v → t*dist y x ≤ dist u x + t*dist v u) →
  pent x ∧ pent y ∧
   ((∃ z, dist z x = dist y x ∧ mark x z ∧ mark z x) ∨
    (∃ (v : E3) (B : E3 ≃ₗᵢ[ℝ] E3),
    let u := y-x
    LinearMap.det B.toLinearMap = 1 ∧ orderOf B = 5 ∧ B u = u ∧
    ‖v‖ = ‖u‖ ∧ 0 < ⟪v,u⟫ ∧ 5*⟪v,u⟫^2 = (‖u‖^2)^2 ∧
    x + -u ∈ X ∧ ∀ i : ℕ, x+(B^i) v ∈ X ∧ x+ -((B^i) v) ∈ X))

def H2 : Prop :=
  ∃ L : ℝ, 10 ≤ L ∧ ∀ (X : Set E3) (r : ℝ), 0 < r → r < 1 →
  IsPackingRadius X r → IsCoveringRadius X 1 →
  (∀ R', IsCoveringRadius X R' → 1 ≤ R') →
  let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  let pent (x : E3) := (∃ A ∈ localRotations X 1 x, orderOf A = 5) ∧
    ∀ A ∈ localRotations X 1 x, orderOf A ∈ ({1,2,3,4,5,6} : Set ℕ)
  ∀ x y, mark x y → pent x → pent y →
  mark y x →
  (kernel X 1 ∩ Metric.closedBall x L).Nonempty ∨
    ∃ u v, mark u v ∧ dist u x ≤ L ∧ dist u x + L*dist v u < L*dist y x

def H3 : Prop :=
  ∃ L : ℝ, 10 ≤ L ∧ ∀ (X : Set E3) (r : ℝ), 0 < r → r < 1 →
  IsPackingRadius X r → IsCoveringRadius X 1 →
  (∀ R', IsCoveringRadius X R' → 1 ≤ R') →
  let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  let pent (x : E3) := (∃ A ∈ localRotations X 1 x, orderOf A = 5) ∧
    ∀ A ∈ localRotations X 1 x, orderOf A ∈ ({1,2,3,4,5,6} : Set ℕ)
  ∀ x y, mark x y → pent x → pent y →
  (∀ z, dist z x = dist y x → mark x z → ¬ mark z x) →
  (∃ (v : E3) (B : E3 ≃ₗᵢ[ℝ] E3),
    let u := y-x
    LinearMap.det B.toLinearMap = 1 ∧ orderOf B = 5 ∧ B u = u ∧
    ‖v‖ = ‖u‖ ∧ 0 < ⟪v,u⟫ ∧ 5*⟪v,u⟫^2 = (‖u‖^2)^2 ∧
    x + -u ∈ X ∧ ∀ i : ℕ, x+(B^i) v ∈ X ∧ x+ -((B^i) v) ∈ X) →
  (kernel X 1 ∩ Metric.closedBall x L).Nonempty ∨
    ∃ u v, mark u v ∧ dist u x ≤ L ∧ dist u x + L*dist v u < L*dist y x

theorem main : H1 → H2 → H3 → OMA.R_delone_set_crystalline_kernel_conjecture_R1.H2 := by
  rintro classify ⟨M,m,two⟩ ⟨L,l,shell⟩
  let t := max M L
  have mt : M ≤ t := le_max_left _ _
  have lt : L ≤ t := le_max_right _ _
  have ht : 10 ≤ t := m.trans mt
  refine ⟨3*t+1,?_⟩
  intro X r hr rs pack cover least a
  by_contra absent
  have ht' : 0 < t := by linarith
  have clear (z : E3) (d : dist z a ≤ 3*t+1) : z ∉ kernel X 1 :=
    fun k => absent ⟨z,k,Metric.mem_closedBall.mpr d⟩
  obtain ⟨w,hw,dw⟩ := cover a
  rw [Metric.mem_closedBall] at dw
  obtain ⟨z,q⟩ := first_partner pack cover hw (clear w (by linarith))
  let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  let J (p : E3 × E3) : ℝ := dist p.1 a + t*dist p.2 p.1
  let S := {p : E3 × E3 | mark p.1 p.2 ∧ J p ≤ 2*t+1}
  have h0 : (w,z) ∈ S := by
    refine ⟨q,?_⟩
    change dist w a + t*dist z w ≤ _
    linarith only [dw,mul_le_mul_of_nonneg_left q.2.2.1 ht'.le]
  have bd (p : E3 × E3) (d : J p ≤ 2*t+1) : dist p.1 a ≤ 2*t+1 :=
    le_trans (le_add_of_nonneg_right (mul_nonneg ht'.le (dist_nonneg (x:=p.2) (y:=p.1)))) d
  have fs : S.Finite := by
    refine ((finite_part pack a (2*t+1)).prod (finite_part pack a (2*t+3))).subset ?_
    rintro ⟨u,v⟩ ⟨e,d⟩
    have h := bd (u,v) d
    refine ⟨⟨e.1,Metric.mem_closedBall.mpr h⟩,e.2.1,Metric.mem_closedBall.mpr ?_⟩
    change dist u a ≤ _ at h
    change dist v a ≤ _
    linarith only [dist_triangle v u a,h,show dist v u ≤ 2 from e.2.2.1]
  obtain ⟨⟨x,y⟩,⟨k,p⟩,minim⟩ := Set.exists_min_image S J fs ⟨_,h0⟩
  have hx : dist x a ≤ 2*t+1 := bd (x,y) p
  have free (z : E3) (_hz : z ∈ X) (d : dist z x ≤ 2) : z ∉ kernel X 1 :=
    clear z (by linarith only [dist_triangle z x a,hx,d,ht])
  have sharp (u v : E3) (edge : mark u v) : t*dist y x ≤ dist u x+t*dist v u := by
    have h : J (x,y) ≤ J (u,v) := by
      rcases le_total (J (u,v)) (2*t+1) with h|h
      · exact minim (u,v) ⟨edge,h⟩
      exact p.trans h
    change dist x a+t*dist y x ≤ dist u a+t*dist v u at h
    linarith only [h,dist_triangle u x a]
  have none (R : ℝ) (hR : R ≤ t) : ¬ (kernel X 1 ∩ Metric.closedBall x R).Nonempty := by
    rintro ⟨z,hz,dz⟩
    rw [Metric.mem_closedBall] at dz
    exact clear z (by linarith only [dist_triangle z x a,hx,hR,dz]) hz
  obtain ⟨cx,cy,alt⟩ := classify X r t pack cover ht x y k free sharp
  have noReverse (z : E3) (d : dist z x = dist y x) (g : mark x z) (f : mark z x) : False := by
    have sh (u v : E3) (e : mark u v) : t*dist z x ≤ dist u x+t*dist v u := by
      rw [d]
      exact sharp u v e
    have cz := (classify X r t pack cover ht x z g free sh).2.1
    obtain ⟨u,v,e,_,drop⟩ := (two X r hr rs pack cover least x z g cx cz f).resolve_left (none M mt)
    exact cannot_shorten (by linarith only [m]) mt dist_nonneg (sh u v e) drop
  rcases alt with ⟨z,d,p,q⟩|ico
  · exact noReverse z d p q
  obtain ⟨u,v,e,_,drop⟩ := (shell X r hr rs pack cover least x y k cx cy noReverse ico).resolve_left
    (none L lt)
  exact cannot_shorten (by linarith only [l]) lt dist_nonneg (sharp u v e) drop

end OMA.R_delone_set_crystalline_kernel_conjecture_R1_H2_R1

import OMAStatements.S_delone_set_crystalline_kernel_conjecture
import Mathlib

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6)
-- Source: N. Dolbilin, Local Groups in Delone Sets, arXiv 2011.00558.
-- The scaling lemmas are adapted from the first reduction in this repository.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373964
-- The exterior visibility issue was also raised in project desk note 3277770.

/-!
# First contact with the crystalline kernel

A marked pair consists of a site and a neighbor moved by an exceptional
rotation of its local cluster. Minimize a distance with a large penalty
on the length of the marked pair. In a proposed hole of radius
(2 * 10^9 + 30) R this gives a sharp local inequality at a bad site.

The first three questions concern the initial shell. A mutual pair
should have a unit chord, a unit chord should propagate to a shell,
and in the absence of any mutual pair of the same length from the
chosen site one should also obtain a shell.

The reduction proves the subsequent passage from this shell to a
finite configuration. Move the face probes simultaneously and take
the first contact away from the six vertex lines. The two radial
roots bound every site outside these lines. The inner contacts force a
new shell whose exceptional axes are radial, even if there are sites
at smaller positive radii. The last question is a finite obstruction
after scaling the distance of the probes from the center to one.

Companion geometric arguments and a proposed interval calculation are
in the crystalline-kernel directory of the public research notes at
https://github.com/bigdog69-lab/open-math-agents/tree/786ac57b2fc1ca53b83bb91d9eeeb345d2a82256/research/chemistry/crystalline-kernel
The four hypotheses below remain separate Lean proof obligations.
-/

namespace OMA.R_delone_set_crystalline_kernel_conjecture_R3

open OMA.S_delone_set_crystalline_kernel_conjecture
open scoped RealInnerProductSpace

/-- In the two-way case an order-five turn at x takes y through
a chord exactly as long as the marked edge. -/
def H1 : Prop :=
  ∀ (X : Set E3) (r : ℝ), IsPackingRadius X r → IsCoveringRadius X 1 →
  let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  ∀ x y, mark x y → (∀ z ∈ X, dist z x ≤ 20 → z ∉ kernel X 1) →
    (∀ u v, mark u v → 10^9*dist y x ≤ dist u x + 10^9*dist v u) →
    mark y x → ∃ A ∈ localRotations X 1 x, orderOf A = 5 ∧ dist (about x A y) y = dist y x

/-- A two-way pair with the unit chord forces a regular shell.
The six vertex lines have an initial gap to the other sites.
A point on a line at a radius at most 5/3 propagates at that radius. -/
def H2 : Prop :=
  ∀ (X : Set E3) (r : ℝ), IsPackingRadius X r → IsCoveringRadius X 1 →
  let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  ∀ x y, mark x y → (∀ z ∈ X, dist z x ≤ 20 → z ∉ kernel X 1) →
    (∀ u v, mark u v → 10^9*dist y x ≤ dist u x + 10^9*dist v u) →
    mark y x → (∃ A ∈ localRotations X 1 x, orderOf A = 5 ∧ dist (about x A y) y = dist y x) →
    ∃ (o : E3) (V : Set E3) (s k a : ℝ),
      0 < k ∧ 5*k^2 = 1 ∧ 0 < a ∧ 3*a^2 = 1+2*k ∧
      V.Finite ∧ V.ncard = 12 ∧ (∀ v ∈ V, -v ∈ V) ∧ (∀ v ∈ V, ‖v‖ = 1) ∧
      (∀ v ∈ V, ∀ w ∈ V, ⟪v,w⟫ = 1 ∨ ⟪v,w⟫ = -1 ∨ ⟪v,w⟫ = k ∨ ⟪v,w⟫ = -k) ∧
      dist o x ≤ 2 ∧ 0 < s ∧ (∀ v ∈ V, o+s • v ∈ X) ∧
      (∀ y ∈ X, ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v) → s < a*dist y o) ∧
      (∀ b : ℝ, 0 < b → b ≤ 5/3 → (∃ v ∈ V, o+b • v ∈ X) → ∀ v ∈ V, o+b • v ∈ X)

/-- If no equally distant marked tip at x gives a two-way pair,
obtain a regular shell with the same geometric properties. -/
def H3 : Prop :=
  ∀ (X : Set E3) (r : ℝ), IsPackingRadius X r → IsCoveringRadius X 1 →
  let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  ∀ x y, mark x y → (∀ z ∈ X, dist z x ≤ 20 → z ∉ kernel X 1) →
    (∀ u v, mark u v → 10^9*dist y x ≤ dist u x + 10^9*dist v u) →
    (∀ z, dist z x = dist y x → mark x z → ¬ mark z x) →
    ∃ (o : E3) (V : Set E3) (s k a : ℝ),
      0 < k ∧ 5*k^2 = 1 ∧ 0 < a ∧ 3*a^2 = 1+2*k ∧
      V.Finite ∧ V.ncard = 12 ∧ (∀ v ∈ V, -v ∈ V) ∧ (∀ v ∈ V, ‖v‖ = 1) ∧
      (∀ v ∈ V, ∀ w ∈ V, ⟪v,w⟫ = 1 ∨ ⟪v,w⟫ = -1 ∨ ⟪v,w⟫ = k ∨ ⟪v,w⟫ = -k) ∧
      dist o x ≤ 2 ∧ 0 < s ∧ (∀ v ∈ V, o+s • v ∈ X) ∧
      (∀ y ∈ X, ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v) → s < a*dist y o) ∧
      (∀ b : ℝ, 0 < b → b ≤ 5/3 → (∃ v ∈ V, o+b • v ∈ X) → ∀ v ∈ V, o+b • v ∈ X)

/-- Finite obstruction at a first contact. Here the center is the origin
and the probes are at unit distance. No covering, packing, or global
symmetry is assumed. Only points at distance at most 2h need to move.
A noncentral contact is preferred if one is available. -/
def H4 : Prop :=
  ∀ (V : Set E3) (k a : ℝ), 0 < k → 5*k^2 = 1 → 0 < a → 3*a^2 = 1+2*k →
    V.Finite → V.ncard = 12 → (∀ v ∈ V, -v ∈ V) → (∀ v ∈ V, ‖v‖ = 1) →
    (∀ v ∈ V, ∀ w ∈ V, ⟪v,w⟫ = 1 ∨ ⟪v,w⟫ = -1 ∨ ⟪v,w⟫ = k ∨ ⟪v,w⟫ = -k) →
  let F : Set E3 := {u | ∃ v ∈ V, ∃ w ∈ V, ∃ x ∈ V,
      ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧ u = (3*a)⁻¹ • (v+w+x)}
  let line (y : E3) := ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = b • v
  ∀ (p h : ℝ), 0 < p → 0 ≤ h → h < 1 → h^2 = p^2+1-2*p*a →
  ∀ z : E3, ¬ line z → p < ‖z‖ → 2*a-p < ‖z‖ →
    (∀ u ∈ F, h ≤ dist z u) → (∃ u ∈ F, dist z u = h) →
  ∀ S : Set E3, S.Finite → z ∈ S → (∀ y ∈ S, ‖y‖ = ‖z‖) →
    (∀ v ∈ V, ∃ B : E3 ≃ₗᵢ[ℝ] E3, LinearMap.det B.toLinearMap = 1 ∧
      B v = v ∧ orderOf B = 5 ∧
      (∀ j : ℕ, ∀ w ∈ V, (B^j) w ∈ V) ∧
      (∀ y ∈ S, dist y (p • v) ≤ 2*h → ∀ j : ℕ, (B^j) y ∈ S)) →
  ∀ A : E3 ≃ₗᵢ[ℝ] E3, LinearMap.det A.toLinearMap = 1 → 0 < orderOf A →
    orderOf A ∉ ({1,2,3,4,6} : Set ℕ) →
    (∀ y : E3, y ∈ S ∨ (∃ v ∈ V, y = p • v) → dist y z ≤ 2*h →
      ∀ j : ℕ,
        let w := about z (A^j) y
        (∀ u ∈ F, h ≤ dist w u) ∧
        (¬ line w → p < ‖w‖ ∧ 2*a-p < ‖w‖ ∧
          (‖z‖ = 1+h → ∀ u ∈ F, dist w u = h → ‖w‖ = 1+h))) → False

section

/-- The set of times at which a witness in the indicated class attains
the minimum of a finite family of continuous functions is closed. -/
lemma closed_wins {ι : Type} {S : Set ι} (fs : S.Finite)
    (f : ι → ℝ → ℝ) (cf : ∀ i ∈ S, Continuous (f i)) (P : ι → Prop) :
    IsClosed {t : ℝ | ∃ i ∈ S, P i ∧ ∀ j ∈ S, f i t ≤ f j t} := by
  have h :
      {t : ℝ | ∃ i ∈ S, P i ∧ ∀ j ∈ S, f i t ≤ f j t} =
      ⋃ i ∈ {i ∈ S | P i}, ⋂ j ∈ S, {t : ℝ | f i t ≤ f j t} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    exact ⟨fun ⟨i,hi,hp,h⟩ => ⟨i,⟨hi,hp⟩,h⟩,fun ⟨i,⟨hi,hp⟩,h⟩ => ⟨i,hi,hp,h⟩⟩
  rw [h]
  apply (fs.subset (fun _ h => h.1)).isClosed_biUnion
  intro i hi
  exact isClosed_iInter fun j => isClosed_iInter fun hj => isClosed_le (cf i hi.1) (cf j hj)

/-- The first parameter at which any witness outside P minimizes. Ties
are essential. All earlier witnesses are in P, and one survives at q. -/
lemma first_tie {ι : Type} {S : Set ι} (fs : S.Finite) (ns : S.Nonempty)
    (f : ι → ℝ → ℝ) (cf : ∀ i ∈ S, Continuous (f i)) (P : ι → Prop)
    (start : ∀ i ∈ S, (∀ j ∈ S, f i 0 ≤ f j 0) → P i)
    (finish : ∀ i ∈ S, (∀ j ∈ S, f i 2 ≤ f j 2) → ¬ P i) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 2 ∧
      (∃ i ∈ S, ¬ P i ∧ ∀ j ∈ S, f i q ≤ f j q) ∧
      (∃ i ∈ S, P i ∧ ∀ j ∈ S, f i q ≤ f j q) ∧
      ∀ t : ℝ, 0 ≤ t → t < q → ∀ i ∈ S, (∀ j ∈ S, f i t ≤ f j t) → P i := by
  let W (Q : ι → Prop) := {t : ℝ | ∃ i ∈ S, Q i ∧ ∀ j ∈ S, f i t ≤ f j t}
  let T := Set.Icc (0:ℝ) 2 ∩ W (fun i => ¬ P i)
  have ht : IsCompact T :=
    isCompact_Icc.inter_right (closed_wins fs f cf (fun i => ¬ P i))
  have ne : T.Nonempty := by
    obtain ⟨i,hi,mi⟩ := Set.exists_min_image S (fun j => f j 2) fs ns
    exact ⟨2,⟨by norm_num,le_rfl⟩,i,hi,finish i hi mi,mi⟩
  obtain ⟨q,⟨⟨hq,h2⟩,hwin⟩,least⟩ := ht.exists_isLeast ne
  have pos : 0 < q := by
    rcases hq.eq_or_lt with h|h
    · obtain ⟨i,hi,hn,mi⟩ := hwin
      subst q
      exact (hn (start i hi mi)).elim
    exact h
  have before (t : ℝ) (a : 0 ≤ t) (b : t < q) (i : ι) (hi : i ∈ S)
      (mi : ∀ j ∈ S, f i t ≤ f j t) : P i := by
    by_contra h
    exact b.not_ge (least (show t ∈ T from ⟨⟨a,b.le.trans h2⟩,i,hi,h,mi⟩))
  have early : Set.Ico (0:ℝ) q ⊆ W P := by
    intro t h
    obtain ⟨i,hi,mi⟩ := Set.exists_min_image S (fun j => f j t) fs ns
    exact ⟨i,hi,before t h.1 h.2 i hi mi,mi⟩
  have last := closure_minimal early (closed_wins fs f cf P)
  rw [closure_Ico pos.ne] at last
  exact ⟨q,pos,h2,hwin,last ⟨pos.le,le_rfl⟩,before⟩

end

section

variable {X V F : Set E3} {r : ℝ} {o : E3}

lemma finite_part (pack : IsPackingRadius X r) (u : E3) (R : ℝ) :
    (X ∩ Metric.closedBall u R).Finite := by
  obtain ⟨t,_,ft,b⟩ := finite_cover_balls_of_compact (isCompact_closedBall u R) pack.1
  have h : (⋃ w ∈ t, X ∩ Metric.ball w r).Finite := ft.biUnion (fun w _ => (pack.2 w).finite)
  refine h.subset ?_
  rintro y ⟨p,q⟩
  obtain ⟨w,u0,e⟩ := Set.mem_iUnion₂.mp (b q)
  exact Set.mem_iUnion₂.mpr ⟨w,u0,p,e⟩

lemma probe_norm {u : E3} (o : E3) (nu : ‖u‖ = 1) {q : ℝ} (pq : 0 ≤ q) :
    dist (o+q • u) o = q := by
  rw [dist_comm,dist_self_add_right,norm_smul,Real.norm_of_nonneg pq,nu,mul_one]

/-- Only the finite patch at radius three is needed to compare all
winners for parameters in [0,2], even for an infinite Delone set. -/
lemma probe_tie (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (o : E3) (ff : F.Finite) (nf : F.Nonempty) (unitF : ∀ u ∈ F, ‖u‖ = 1)
    (P : E3 → Prop)
    (start : ∀ z ∈ X, (∀ y ∈ X, dist z o ≤ dist y o) → P z)
    (finish : ∀ z ∈ X, ∀ u ∈ F, dist z (o+(2:ℝ) • u) ≤ 1 → ¬ P z) :
    ∃ q h : ℝ, 0 < q ∧ q ≤ 2 ∧ 0 ≤ h ∧ h ≤ 1 ∧
      (∀ y ∈ X, ∀ u ∈ F, h ≤ dist y (o+q • u)) ∧
      (∃ z ∈ X, ∃ u ∈ F, ¬ P z ∧ dist z (o+q • u) = h) ∧
      (∃ z ∈ X, ∃ u ∈ F, P z ∧ dist z (o+q • u) = h) ∧
      ∀ t : ℝ, 0 ≤ t → t < q →
        ∃ x ∈ X, ∃ u ∈ F, P x ∧ ∀ y ∈ X, ∀ w ∈ F, dist x (o+t • u) ≤ dist y (o+t • w) := by
  let S := (X ∩ Metric.closedBall o 3) ×ˢ F
  let f (i : E3 × E3) (t : ℝ) := dist i.1 (o+t • i.2)
  have fs : S.Finite := (finite_part pack o 3).prod ff
  obtain ⟨v,hv⟩ := nf
  obtain ⟨a,ha,da⟩ := cover o
  rw [Metric.mem_closedBall] at da
  have ne : S.Nonempty := ⟨(a,v),⟨ha,Metric.mem_closedBall.mpr (show dist a o ≤ 3 by linarith)⟩,hv⟩
  have cf (i : E3 × E3) (_ : i ∈ S) : Continuous (f i) :=
    continuous_const.dist (continuous_const.add (continuous_id.smul continuous_const))
  have bound (q : ℝ) (pq : 0 ≤ q) (eq : q ≤ 2) (i : E3 × E3)
      (mi : ∀ j ∈ S, f i q ≤ f j q) :
      f i q ≤ 1 ∧ ∀ y ∈ X, ∀ u ∈ F, f i q ≤ dist y (o+q • u) := by
    obtain ⟨x,hx,dx⟩ := cover (o+q • v)
    rw [Metric.mem_closedBall] at dx
    have small : dist x o ≤ 3 := by
      linarith only [dist_triangle x (o+q • v) o,probe_norm o (unitF v hv) pq,eq,dx]
    have one := (mi (x,v) ⟨⟨hx,Metric.mem_closedBall.mpr small⟩,hv⟩).trans dx
    refine ⟨one,?_⟩
    intro y hy u hu
    by_cases h : dist y o ≤ 3
    · exact mi (y,u) ⟨⟨hy,Metric.mem_closedBall.mpr h⟩,hu⟩
    linarith only [h,one,eq,dist_triangle y (o+q • u) o,probe_norm o (unitF u hu) pq]
  have left (i : E3 × E3) (hi : i ∈ S) (mi : ∀ j ∈ S, f i 0 ≤ f j 0) : P i.1 := by
    apply start i.1 hi.1.1
    intro y hy
    simpa only [f,zero_smul,add_zero] using
      (bound 0 le_rfl (by norm_num) i mi).2 y hy v hv
  have right (i : E3 × E3) (hi : i ∈ S) (mi : ∀ j ∈ S, f i 2 ≤ f j 2) : ¬ P i.1 :=
    finish i.1 hi.1.1 i.2 hi.2 (bound 2 (by norm_num) le_rfl i mi).1
  obtain ⟨q,pos,two,⟨i,hi,pi,mi⟩,⟨j,hj,pj,mj⟩,prior⟩ :=
    first_tie fs ne f cf (fun i => P i.1) left right
  obtain ⟨one,all⟩ := bound q pos.le two i mi
  refine ⟨q,f i q,pos,two,dist_nonneg,one,all,⟨i.1,hi.1.1,i.2,hi.2,pi,rfl⟩,
    ⟨j.1,hj.1.1,j.2,hj.2,pj,le_antisymm (mj i hi) (mi j hj)⟩,?_⟩
  intro t a b
  obtain ⟨k,hk,mk⟩ := Set.exists_min_image S (fun i => f i t) fs ne
  exact ⟨k.1,hk.1.1,k.2,hk.2,prior t a b k hk mk,(bound t a (b.le.trans two) k mk).2⟩

end

section

variable {X V F : Set E3} {o v u z : E3} {p q h a s r : ℝ}

lemma point_formula (o z : E3) (nu : ‖u‖ = 1) (q : ℝ) :
    dist z (o + q • u)^2 =
      dist z o ^ 2 + q^2 - 2*q*⟪z-o,u⟫ := by
  rw [dist_eq_norm,dist_eq_norm,← sub_sub,norm_sub_sq_real,inner_smul_right,
    norm_smul,nu,mul_one,Real.norm_eq_abs,sq_abs]
  ring

lemma radial_formula (o : E3) (nv : ‖v‖ = 1) (nu : ‖u‖ = 1) (p q : ℝ) :
    dist (o + p • v) (o + q • u)^2 =
      p^2 + q^2 - 2*q*p*⟪v,u⟫ := by
  rw [point_formula _ _ nu,dist_comm,dist_self_add_right,norm_smul,nv,
    mul_one,Real.norm_eq_abs,sq_abs,add_sub_cancel_left,real_inner_smul_left]
  ring

lemma radial_bound (o : E3) (nv : ‖v‖ = 1) (nu : ‖u‖ = 1) (pp : 0 ≤ p)
    (pq : 0 ≤ q) (angle : ⟪v,u⟫ ≤ a) :
    p^2+q^2-2*q*p*a ≤ dist (o+p • v) (o+q • u)^2 := by
  rw [radial_formula _ nv nu]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left angle (by positivity)) _

lemma closer_than_line (o z : E3) (nu : ‖u‖ = 1) (pq : 0 < q)
    (near : a*dist z o < ⟪z-o,u⟫) :
    dist z (o+q • u)^2 < dist z o ^ 2+q^2-2*q*dist z o*a := by
  rw [point_formula _ _ nu]
  linarith only [mul_lt_mul_of_pos_left near (show 0 < 2*q by positivity)]

lemma ray_cost_floor (p : ℝ) (pp : 0 ≤ p) (pq : 0 ≤ q)
    (_lo : 0 < a) (hi : a ≤ 4/5) :
    9/25*q^2 ≤ p^2+q^2-2*q*p*a := by
  nlinarith only [sq_nonneg (p-4/5*q), mul_le_mul_of_nonneg_left hi
    (show 0 ≤ 2*q*p by positivity)]

lemma ray_cost_bound (pp : 0 ≤ p) (pq : 0 ≤ q) (lo : 0 < a) (hi : a ≤ 4/5)
    (e : h^2 = p^2+q^2-2*q*p*a) (ph : 0 ≤ h) (h1 : h ≤ 1) :
    p ≤ 5/3 ∧ q ≤ 5/3 := by
  constructor
  · nlinarith only [ray_cost_floor q pq pp lo hi,e,h1,ph]
  · nlinarith only [ray_cost_floor p pp pq lo hi,e,h1,ph]

lemma strict_shell (sa : 0 < a) (hi : a ≤ 4/5) (ps : 0 < s)
    (pq : 0 ≤ q) (hs : h^2 ≤ s^2+q^2-2*q*s*a) (away : s < a*(h+q)) : h < q := by
  by_contra! bad
  have f := mul_neg_of_neg_of_pos (sub_neg.mpr away)
    (show 0 < s+a*(h-q) by nlinarith only [ps,mul_nonneg sa.le (sub_nonneg.mpr bad)])
  have g := mul_nonneg (show 0 ≤ 1-a^2 by nlinarith only [hi,sa])
    (show 0 ≤ h^2-q^2 by nlinarith only [bad,pq])
  linarith only [f,g,hs]

lemma above_roots (big : a*q < r)
    (diff : p^2+q^2-2*q*p*a < r^2+q^2-2*q*r*a) :
    p < r ∧ 2*a*q-p < r := by
  constructor
  · by_contra! le
    have prod := mul_nonneg (sub_nonneg.mpr le)
      (show 0 ≤ p+r-2*a*q by linarith)
    linarith only [diff,prod]
  by_contra! le
  have prod := mul_nonneg (show 0 ≤ r-p by linarith)
    (show 0 ≤ 2*a*q-p-r by linarith)
  linarith only [diff,prod]

end

section

variable {t d k b c : ℝ}

/-- If a strict interior image lies on a vertex ray, its radius must
be in a short interval. -/
lemma small_root (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (tp : 0 ≤ t) (tl : t < 1)
    (dot : c = 1 ∨ c = -1 ∨ c = k ∨ c = -k)
    (e : t^2 + 1 - 2*t*c = 2 - 2*k) :
    1/20 < t ∧ t ≤ 1-2*k := by
  have lo : -1 ≤ c := by rcases dot with a|a|a|a <;> linarith
  have hi : c ≤ -k ∨ k ≤ c := by
    rcases dot with a|a|a|a <;> [right;left;right;left] <;> linarith
  constructor
  · by_contra! bad
    nlinarith only [k1,e,mul_le_mul_of_nonneg_left lo tp,
      mul_self_le_mul_self tp bad,bad]
  rcases hi with a|a
  · by_contra! bad
    have g := mul_pos (sub_pos.mpr bad) (add_pos_of_nonneg_of_pos tp zero_lt_one)
    linarith only [e,g,mul_le_mul_of_nonneg_left a tp]
  have g := mul_pos (sub_pos.mpr tl) (show 0 < t+1-2*k by linarith)
  linarith only [e,g,mul_le_mul_of_nonneg_left a tp]

/-- A second image cannot be on any ray. The two numerical margins
are 0.78 for radius and 0.95 for distance to the pivot. -/
lemma no_second (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (tp : 1/20 < t) (tl : t ≤ 1-2*k)
    (lb : 78/100 ≤ b) (ub : b ≤ 1)
    (dot : c = 1 ∨ c = -1 ∨ c = k ∨ c = -k)
    (e : b^2 + 1 - 2*b*c = (1-t)^2) : False := by
  rcases dot with rfl|c1
  · have f := mul_pos (show 0 < b-t by linarith) (show 0 < 2-b-t by linarith)
    linarith only [e,f]
  have g : c ≤ 448/1000 := by rcases c1 with h|h|h <;> linarith
  have f := mul_nonneg (sub_nonneg.mpr lb) (show 0 ≤ b+78/100-2*(448/1000) by linarith)
  have l := mul_le_mul_of_nonneg_left g (show 0 ≤ b by linarith)
  have m := mul_pos (show 0 < t-1/20 by linarith) (show 0 < 2-t-1/20 by linarith)
  linarith only [e,f,l,m]

end

section

variable {V Y : Set E3} {v w y : E3} {A : E3 ≃ₗᵢ[ℝ] E3} {k t : ℝ}

lemma image_dist (v w : E3) (A : E3 ≃ₗᵢ[ℝ] E3) :
    dist (v+A (w-v)) v = dist w v := by
  rw [dist_eq_norm,add_sub_cancel_left,A.norm_map,dist_eq_norm]

lemma image_norm (nv : ‖v‖ = 1) (nw : ‖w‖ = 1)
    (A : E3 ≃ₗᵢ[ℝ] E3) :
    ‖v + A (w-v)‖^2 = 1 + 2 * ⟪A.symm v - v,w-v⟫ := by
  have e : ⟪v,A (w-v)⟫ = ⟪A.symm v,w-v⟫ := by
    rw [A.symm.inner_map_eq_flip]
    rfl
  rw [norm_add_sq_real,e,A.norm_map,inner_sub_left,inner_sub_right v,
    norm_sub_sq_real,real_inner_self_eq_norm_sq,nv,nw,real_inner_comm w v]
  ring

lemma carrier_distance (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (t : ℝ) :
    dist (t • w) v ^ 2 = t^2+1-2*t*⟪v,w⟫ := by
  rw [dist_comm,dist_eq_norm,norm_sub_sq_real,norm_smul,nv,nw,
    mul_one,Real.norm_eq_abs,sq_abs,inner_smul_right]
  ring

lemma radial_repeat (nv : ‖v‖ = 1) (vw : ⟪v,w⟫ = k) (nw : ‖w‖ = 1)
    (k0 : 447/1000 ≤ k)
    (small : ‖v + A (w-v)‖ = t) (tp : 1/20 < t) (tl : t ≤ 1-2*k) :
    78/100 ≤ ‖v+A (t • v-v)‖ ∧ ‖v+A (t • v-v)‖ ≤ 1 := by
  let y := v + A (w-v)
  have yy : ‖y‖ = t := small
  have n2 := norm_sub_le y (v-A v)
  rw [show y-(v-A v) = A w by unfold y; rw [map_sub]; abel,yy,A.norm_map,nw] at n2
  have ex : v+A (t • v-v) = v-A v + t • A v := by rw [map_sub,map_smul]; abel
  have t0 : 0 < t := by linarith
  have t1 : t ≤ 1 := by linarith
  constructor
  · have f := norm_sub_le (v+A (t • v-v)) (t • A v)
    rw [ex,add_sub_cancel_right,norm_smul,A.norm_map,nv,mul_one,
      Real.norm_of_nonneg t0.le] at f
    rw [ex]
    linarith only [k0,tl,n2,f]
  have c : 1-k-t ≤ ⟪v,A v⟫ := by
    have g := real_inner_le_norm (-A v) y
    rw [norm_neg,A.norm_map,nv,yy,inner_neg_left] at g
    unfold y at g
    rw [inner_add_right, A.inner_map_map,inner_sub_right,real_inner_self_eq_norm_sq,
      nv,vw,real_inner_comm] at g
    linarith
  have g := mul_le_mul_of_nonneg_right c (sub_nonneg.mpr t1)
  have ed : v + A (t • v-v) = v-(1-t) • A v := by
    rw [map_sub,map_smul,sub_smul,one_smul]
    abel
  rw [ed]
  have m : ‖v-(1-t) • A v‖^2 ≤ 1 := by
    rw [norm_sub_sq_real,norm_smul,A.norm_map,nv,mul_one,Real.norm_eq_abs,sq_abs,
      inner_smul_right]
    linarith only [g,mul_le_mul_of_nonneg_right tl (sub_nonneg.mpr t1)]
  nlinarith only [m,sq_nonneg (‖v-(1-t) • A v‖-1)]

end

section

variable {V Y : Set E3} {v w y : E3} {A : E3 ≃ₗᵢ[ℝ] E3} {k t : ℝ}

lemma expressed_on_ray (unitV : ∀ v ∈ V, ‖v‖ = 1)
    (rays : ∀ z ∈ Y, ‖z‖ ≤ 1 → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ z = b • v)
    (hy : y ∈ Y) (ly : ‖y‖ ≤ 1) :
    ∃ v ∈ V, y = ‖y‖ • v := by
  obtain ⟨v,hv,b,pb,rfl⟩ := rays y hy ly
  exact ⟨v,hv,by rw [norm_smul,unitV _ hv,mul_one,Real.norm_of_nonneg pb]⟩

set_option maxHeartbeats 600000 in
/-- A local move about v cannot send an adjacent w strictly inside
the unit shell if all interior sites lie on full vertex shells. -/
lemma neighbor_stays_out (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (unitV : ∀ v ∈ V, ‖v‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (rays : ∀ z ∈ Y, ‖z‖ ≤ 1 → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ z = b • v)
    (full : ∀ z ∈ Y, 0 < ‖z‖ → ‖z‖ ≤ 1 → ∀ v ∈ V, ‖z‖ • v ∈ Y)
    (seen : ∀ u ∈ Y, dist u v ≤ 6/5 → v+A (u-v) ∈ Y)
    (hv : v ∈ V) (hw : w ∈ V) (hy : w ∈ Y) (vw : ⟪v,w⟫ = k) :
    1 ≤ ‖v+A (w-v)‖ := by
  by_contra! inside
  have nv := unitV _ hv
  have nw := unitV _ hw
  let y := v+A (w-v)
  have d : dist w v ^ 2 = 2-2*k := by
    rw [dist_comm,dist_eq_norm,norm_sub_sq_real,nv,nw,vw]; ring
  have sy : y ∈ Y := seen _ hy (by nlinarith only [d,k0,sq_nonneg (dist w v-6/5)])
  obtain ⟨u,hu,eq⟩ := expressed_on_ray unitV rays sy inside.le
  have distY : ‖y‖^2+1-2*‖y‖*⟪v,u⟫ = 2-2*k := by
    rw [← carrier_distance nv (unitV _ hu),← eq]
    exact (congrArg (fun t : ℝ => t^2) (image_dist v w A)).trans d
  obtain ⟨tp,tl⟩ := small_root k0 k1 (norm_nonneg _) inside (angles v hv u hu) distY
  have tpos : 0 < ‖y‖ := by linarith only [tp]
  have m : dist (‖y‖ • v) v = 1-‖y‖ := by
    rw [dist_comm,dist_eq_norm]
    rw [show v-‖y‖ • v = (1-‖y‖) • v by rw [sub_smul,one_smul],
      norm_smul,nv,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr (show ‖y‖ ≤ 1 from inside.le))]
  let z := v+A (‖y‖ • v-v)
  have hz : z ∈ Y := seen _ (full y sy tpos inside.le v hv) (by rw [m]; linarith only [tp])
  obtain ⟨lb,ub⟩ := radial_repeat nv vw nw k0 (show ‖v+A (w-v)‖ = ‖y‖ from rfl) tp tl
  obtain ⟨b,hb,e⟩ := expressed_on_ray unitV rays hz ub
  have dZ : ‖z‖^2+1-2*‖z‖*⟪v,b⟫ = (1-‖y‖)^2 := by
    rw [← carrier_distance nv (unitV _ hb),← e]
    exact congrArg (fun t : ℝ => t^2) ((image_dist v (‖y‖ • v) A).trans m)
  exact no_second k0 k1 tp tl lb ub (angles v hv b hb) dZ

end

section

open Submodule

variable {A : E3 ≃ₗᵢ[ℝ] E3} {u v w z : E3}

lemma adjoint_det (f : E3 →ₗ[ℝ] E3) :
    LinearMap.det (LinearMap.adjoint f) = LinearMap.det f := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose,LinearMap.det_toMatrix,star_trivial]

lemma has_axis (h : LinearMap.det A.toLinearMap = 1) : ∃ v : E3, v ≠ 0 ∧ A v = v := by
  let d := A.toLinearMap - LinearMap.id
  have hneg : LinearMap.det (-d) = -LinearMap.det d := by
    rw [← neg_one_smul ℝ d,LinearMap.det_smul,finrank_euclideanSpace_fin]
    ring
  have eq : -d = A.toLinearMap.comp (LinearMap.adjoint d) := by
    simp only [d,map_sub,A.adjoint_toLinearMap_eq_symm,LinearMap.adjoint_id]
    ext v : 1
    change -(A v-v) = A (A.symm v-v)
    rw [map_sub,A.apply_symm_apply,neg_sub]
  have e := congrArg LinearMap.det eq
  rw [hneg,LinearMap.det_comp,adjoint_det,h,one_mul] at e
  have k : LinearMap.det d = 0 := by linarith
  obtain ⟨u,j,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp k)
  exact ⟨u,n,sub_eq_zero.mp (show A u-u = 0 from j)⟩

lemma preserves_ortho (A : E3 ≃ₗᵢ[ℝ] E3) {u v : E3} (e : A u = u) (z : ⟪v,u⟫ = 0) :
    ⟪A v,u⟫ = 0 := by
  rw [← e,A.inner_map_map,z]

lemma shift_ortho (A : E3 ≃ₗᵢ[ℝ] E3) {u : E3} (e : A u = u) (v : E3) :
    ⟪A v-v,u⟫ = 0 := by
  rw [inner_sub_left,← e,A.inner_map_map,e,sub_self]

lemma perp_span (hu : u ≠ 0) (hv : v ∉ ℝ ∙ u)
    (uw : ⟪w,u⟫ = 0) (vw : ⟪w,v⟫ = 0) (nw : w ≠ 0)
    (uz : ⟪z,u⟫ = 0) (vz : ⟪z,v⟫ = 0) : z ∈ ℝ ∙ w := by
  let W := (ℝ ∙ u) ⊔ (ℝ ∙ v)
  have lt : ℝ ∙ u < W := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro eq
    exact hv (eq.symm ▸ (show v ∈ W from
      (show (ℝ ∙ v) ≤ W from le_sup_right) (mem_span_singleton_self v)))
  have dim := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton hu] at dim
  have sum := W.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at sum
  have mem (x : E3) (ux : ⟪x,u⟫ = 0) (vx : ⟪x,v⟫ = 0) : x ∈ Wᗮ := by
    unfold W
    rw [← inf_orthogonal]
    exact ⟨mem_orthogonal_singleton_iff_inner_left.mpr ux,mem_orthogonal_singleton_iff_inner_left.mpr vx⟩
  have wz : Wᗮ = ℝ ∙ w := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_le
    · exact (span_singleton_le_iff_mem _ _).mpr (mem w uw vw)
    rw [finrank_span_singleton nw]
    omega
  exact wz ▸ mem z uz vz

lemma not_multiple (u v : E3) (z : ⟪v,u⟫ = 0) (n : v ≠ 0) : v ∉ ℝ ∙ u := by
  rintro h
  obtain ⟨a,r⟩ := mem_span_singleton.mp h
  have d : ⟪v,v⟫ = 0 := by
    calc ⟪v,v⟫ = ⟪v,a • u⟫ := by rw [r]
         _ = 0 := by rw [inner_smul_right,z,mul_zero]
  exact n (inner_self_eq_zero.mp d)

lemma perp_last (hu : u ≠ 0) (hv : v ∉ ℝ ∙ u)
    (uw : ⟪w,u⟫ = 0) (vw : ⟪w,v⟫ = 0) (nw : w ≠ 0)
    (uz : ⟪z,u⟫ = 0) (vz : ⟪z,v⟫ = 0) (wz : ⟪z,w⟫ = 0) : z = 0 := by
  by_contra ne
  exact not_multiple w z wz ne (perp_span hu hv uw vw nw uz vz)

lemma sq_of_fixed (hu : u ≠ 0) (hv : v ∉ ℝ ∙ u) (au : A u = u) (av : A v = v) :
    A^2 = 1 := by
  ext x : 1
  change A (A x) = x
  by_cases hx : A x = x
  · rw [hx,hx]
  let w := A x - x
  have hw : w ≠ 0 := sub_ne_zero.mpr hx
  have e := shift_ortho A au x
  have f := shift_ortho A av x
  obtain ⟨c,k⟩ := mem_span_singleton.mp (perp_span hu hv e f hw
    (preserves_ortho A au e) (preserves_ortho A av f))
  change c • w = A w at k
  have abs : |c| = 1 := by
    have h := congrArg norm k
    rw [norm_smul,Real.norm_eq_abs,A.norm_map] at h
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hw) (h.trans (one_mul _).symm)
  have ec' : c = 1 ∨ c = -1 := by
    rcases abs_choice c with r|r <;> [left;right] <;> linarith
  rcases ec' with ec|ec
  · rw [ec,one_smul] at k
    exact (hw (inner_self_eq_zero.mp (shift_ortho A k.symm x))).elim
  rw [ec,neg_one_smul] at k
  unfold w at k
  rw [neg_sub,map_sub] at k
  exact (sub_left_inj.mp k).symm

lemma bad_four (h : orderOf A ∉ ({1,2,3,4,6} : Set ℕ)) : A^4 ≠ 1 := by
  intro e
  apply h
  have d := orderOf_dvd_of_pow_eq_one e
  have s := Nat.le_of_dvd (by decide : 0 < 4) d
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  have hp := Nat.pos_of_dvd_of_pos d (by decide)
  omega

lemma pow_point (A : E3 ≃ₗᵢ[ℝ] E3) (t : A v = v) (k : ℕ) : (A^k) v = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    change (A^k) (A v) = v
    rw [t,ih]

lemma move_twice (h : LinearMap.det A.toLinearMap = 1) (k : orderOf A ∉ ({1,2,3,4,6} : Set ℕ)) (e : A v ≠ v) : A (A v) ≠ v := by
  obtain ⟨u,n,u0⟩ := has_axis h
  have a : v ∉ ℝ ∙ u := by
    intro t
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp t
    exact e (by rw [map_smul,u0])
  intro q
  have z := sq_of_fixed n a (pow_point A u0 2) q
  rw [← pow_mul] at z
  exact bad_four k z

lemma swing_ne (h : LinearMap.det A.toLinearMap = 1) (k : orderOf A ∉ ({1,2,3,4,6} : Set ℕ)) (e : A v ≠ v) : (A v - A.symm v) ≠ 0 := by
  intro z
  have eq := sub_eq_zero.mp z
  exact move_twice h k e (by rw [eq,A.apply_symm_apply])

lemma backward_fixed (A : E3 ≃ₗᵢ[ℝ] E3) (e : A u = u) : A.symm u = u := by
  exact A.symm_apply_eq.mpr e.symm

lemma swing_axis (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) (e : A u = u) : ⟪(A v - A.symm v),u⟫ = 0 := by
  have f := shift_ortho A e v
  have g := shift_ortho A.symm (backward_fixed A e) v
  rw [inner_sub_left] at f g
  rw [inner_sub_left]
  linarith

lemma swing_self (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) : ⟪(A v - A.symm v),v⟫ = 0 := by
  rw [inner_sub_left,A.inner_map_eq_flip,real_inner_comm v,sub_self]

lemma fixes_swing (A : E3 ≃ₗᵢ[ℝ] E3) {k : ℕ} (e : (A^k) v = v) : (A^k) ((A v - A.symm v)) = (A v - A.symm v) := by
  have aux : (A^k) * A = A * (A^k) := by rw [← pow_succ,← pow_succ']
  have c (x : E3) : (A^k) (A x) = A ((A^k) x) := congrArg (fun f : E3 ≃ₗᵢ[ℝ] E3 => f x) aux
  rw [map_sub,c,e]
  have g : (A^k) (A.symm v) = A.symm v := by
    apply A.injective
    rw [← c,A.apply_symm_apply,e]
  rw [g]

lemma no_return (h : LinearMap.det A.toLinearMap = 1) (k : orderOf A ∉ ({1,2,3,4,6} : Set ℕ)) (e : A v ≠ v)
    {j : ℕ} (q : A^j ≠ 1) : (A^j) v ≠ v := by
  obtain ⟨u,n,u0⟩ := has_axis h
  have a : v ∉ ℝ ∙ u := by
    intro t
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp t
    exact e (by rw [map_smul,u0])
  intro eq
  apply q
  ext x : 1
  exact sub_eq_zero.mp (perp_last n a (swing_axis A v u0)
    (swing_self A v) (swing_ne h k e)
    (shift_ortho _ (pow_point A u0 j) x)
    (shift_ortho _ eq x) (shift_ortho _ (fixes_swing A eq) x))

end

section

variable {A : E3 ≃ₗᵢ[ℝ] E3} {v : E3}

/-- Four consecutive powers suffice. Nonnegativity of the squared norm
of five iterates forces one of the four scalar products to be at least
-1/4. We do not need to select a generator or compute its angle. -/
lemma four_iterates (A : E3 ≃ₗᵢ[ℝ] E3) (hv : ‖v‖ = 1) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 ∧ -(1/4 : ℝ) ≤ ⟪v,(A^j) v⟫ := by
  by_contra d
  have bad (j : ℕ) (a : 1 ≤ j) (b : j ≤ 4) : ⟪v,(A^j) v⟫ < -(1/4 : ℝ) :=
    lt_of_not_ge (fun h => d ⟨j,a,b,h⟩)
  have e1 : ⟪v,A v⟫ < -(1/4 : ℝ) := bad 1 le_rfl (by decide)
  have e2 : ⟪v,A (A v)⟫ < -(1/4 : ℝ) := bad 2 (by decide) (by decide)
  have e3 : ⟪v,A (A (A v))⟫ < -(1/4 : ℝ) := bad 3 (by decide) (by decide)
  have e4 : ⟪v,A (A (A (A v)))⟫ < -(1/4 : ℝ) := bad 4 (by decide) le_rfl
  have sum := sq_nonneg ‖v+A v+A (A v)+A (A (A v))+A (A (A (A v)))‖
  simp only [norm_add_sq_real,inner_add_left,A.inner_map_map,A.norm_map,hv] at sum
  linarith only [sum,e1,e2,e3,e4]

lemma positive_power (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ))
    {j : ℕ} (js : 1 ≤ j) (jb : j ≤ 4) : A^j ≠ 1 := by
  intro e
  have d := orderOf_dvd_of_pow_eq_one e
  have s := Nat.le_of_dvd js d
  have l := Nat.pos_of_dvd_of_pos d js
  apply bad
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  omega

lemma inward_normal (proper : LinearMap.det A.toLinearMap = 1)
    (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ))
    (hv : ‖v‖ = 1) (move : A v ≠ v) :
    ∃ j : ℕ, ⟪v-(A^j).symm v,v⟫ < (794/1000)*‖v-(A^j).symm v‖ := by
  obtain ⟨j,pos,bd,hi⟩ := four_iterates A hv
  have ne := no_return proper bad move (positive_power bad pos bd)
  let B := A^j
  let w := v-B.symm v
  have nr : 0 < ‖w‖ := by
    apply norm_pos_iff.mpr
    intro h
    exact ne (B.eq_symm_apply.mp (sub_eq_zero.mp h))
  have e : ⟪v,B.symm v⟫ = ⟪v,(A^j) v⟫ := by
    rw [← B.inner_map_eq_flip,real_inner_comm]
  have e1 : ‖w‖^2 = 2-2*⟪v,(A^j) v⟫ := by
    unfold w
    rw [norm_sub_sq_real,e,B.symm.norm_map,hv]
    ring
  have e2 : 2*⟪w,v⟫ = ‖w‖^2 := by
    rw [e1]
    unfold w
    rw [inner_sub_left,real_inner_self_eq_norm_sq,hv,real_inner_comm,e]
    ring
  have bound : ‖w‖ < 2*(794/1000:ℝ) := by nlinarith only [hi,e1,sq_nonneg (‖w‖-2*(794/1000))]
  refine ⟨j,?_⟩
  change ⟪w,v⟫ < _
  change ⟪w,v⟫ < (794/1000) * ‖w‖
  linarith only [e2,mul_lt_mul_of_pos_right bound nr]

end

section

variable {X V Y : Set E3} {A : E3 ≃ₗᵢ[ℝ] E3} {x v y o : E3} {k p r : ℝ}

lemma steps (h : A ∈ localRotations X 1 x) (hy : y ∈ X) (d : dist y x ≤ 2) (i : ℕ) :
    about x (A^i) y ∈ cluster X x 2 := by
  induction i with
  | zero =>
    change x+(y-x) ∈ cluster X x 2
    rw [add_sub_cancel]
    exact ⟨hy,Metric.mem_closedBall.mpr d⟩
  | succ i ih =>
    have eq : about x A '' cluster X x 2 = cluster X x 2 := by
      simpa only [mul_one] using h.2
    have f := Set.mem_image_of_mem (about x A) ih
    rw [eq] at f
    unfold about at f ⊢
    rw [add_sub_cancel_left] at f
    rw [pow_succ']
    exact f

lemma dilated_dist (o v w : E3) (hp : 0 < p) :
    dist (o+p • w) (o+p • v) = p * dist w v := by
  rw [dist_eq_norm,dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,
    norm_smul,Real.norm_of_nonneg hp.le]

lemma in_unit_ball (hp : 0 < p)
    (rays : ∀ y ∈ X, dist y o ≤ p → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v) :
    ∀ y ∈ {w : E3 | o+p • w ∈ X}, ‖y‖ ≤ 1 → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = b • v := by
  intro y hy ny
  have d : dist (o+p • y) o ≤ p := by
    rw [dist_comm,dist_self_add_right,norm_smul,Real.norm_of_nonneg hp.le]
    exact mul_le_of_le_one_right hp.le ny
  obtain ⟨v,hv,b,pb,eq⟩ := rays _ hy d
  have e : p • y = b • v := add_left_cancel eq
  refine ⟨v,hv,p⁻¹*b,by positivity,?_⟩
  rw [mul_smul,← e,inv_smul_smul₀ hp.ne']

lemma shell_radii (hp : 0 < p) (bp : p ≤ 5/3)
    (rays : ∀ y ∈ X, dist y o ≤ p → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v)
    (unitV : ∀ v ∈ V, ‖v‖ = 1)
    (expand : ∀ b : ℝ, 0 < b → b ≤ 5/3 → (∃ v ∈ V, o+b • v ∈ X) →
      ∀ v ∈ V, o+b • v ∈ X) :
    let Y := {w : E3 | o+p • w ∈ X}
    ∀ y ∈ Y, 0 < ‖y‖ → ‖y‖ ≤ 1 → ∀ v ∈ V, ‖y‖ • v ∈ Y := by
  intro Y y hy py ny v hv
  obtain ⟨u,hu,m⟩ := expressed_on_ray unitV (in_unit_ball hp rays) hy ny
  have b := (mul_le_of_le_one_right hp.le ny).trans bp
  have e : o+(p*‖y‖) • u ∈ X := by
    rw [mul_smul,← m]
    exact hy
  have d := expand _ (mul_pos hp py) b ⟨u,hu,e⟩ v hv
  rw [mul_smul] at d
  exact d

lemma pull_move (hp : 0 < p) (bp : p ≤ 5/3)
    (h : A ∈ localRotations X 1 (o+p • v)) (i : ℕ) :
    let Y := {w : E3 | o+p • w ∈ X}
    ∀ y ∈ Y, dist y v ≤ 6/5 → v+(A^i) (y-v) ∈ Y := by
  intro Y y hy d
  have small : dist (o+p • y) (o+p • v) ≤ 2 := by
    rw [dilated_dist _ _ _ hp]
    linarith only [mul_le_mul_of_nonneg_left d hp.le,bp]
  have g := (steps h hy small i).1
  unfold about at g
  rw [add_sub_add_left_eq_sub,← smul_sub,map_smul,add_assoc,← smul_add] at g
  exact g

end

section

variable {X V : Set E3} {A : E3 ≃ₗᵢ[ℝ] E3} {x v y o : E3} {k p r : ℝ}

/- Radiality at the new shell. The elementary support condition is on
a single vertex star. An arbitrary forbidden-order local rotation fixes v. -/
set_option maxHeartbeats 500000 in
theorem lock_axis (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (unitV : ∀ v ∈ V, ‖v‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (star : ∀ v ∈ V, ∀ q : E3, ⟪q,v⟫ < 794/1000 * ‖q‖ →
      ∃ w ∈ V, ⟪v,w⟫ = k ∧ ⟪q,v⟫ < ⟪q,w⟫)
    (pp : 0 < p) (bp : p ≤ 5/3)
    (rays : ∀ y ∈ X, dist y o ≤ p → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v)
    (expand : ∀ b : ℝ, 0 < b → b ≤ 5/3 → (∃ v ∈ V, o+b • v ∈ X) →
      ∀ v ∈ V, o+b • v ∈ X)
    (shell : ∀ w ∈ V, o+p • w ∈ X) (hv : v ∈ V)
    (h : A ∈ localRotations X 1 (o+p • v)) (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ)) :
    A v = v := by
  by_contra mov
  obtain ⟨j,tilt⟩ := inward_normal h.1 bad (unitV _ hv) mov
  obtain ⟨w,hw,vw,closer⟩ := star v hv _ tilt
  have g := neighbor_stays_out k0 k1 unitV angles (in_unit_ball pp rays)
    (shell_radii pp bp rays unitV expand) (pull_move pp bp h j) hv hw (shell w hw) vw
  have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) g 2
  rw [image_norm (unitV _ hv) (unitV _ hw)] at z
  rw [show (A^j).symm v-v = -(v-(A^j).symm v) by rw [neg_sub],inner_neg_left,
    inner_sub_right] at z
  linarith only [closer,z]

lemma common_sphere (a b c : E3) {h : ℝ} (ha : dist a c = h)
    (hb : dist b c = h) : dist a b ≤ 2*h := by
  linarith only [dist_triangle a c b,dist_comm b c,ha,hb]

lemma face_near {a q h : ℝ} (ha : 0 ≤ h) (unitV : ‖v‖ = 1) (unitU : ‖y‖ = 1)
    (vu : ⟪v,y⟫ = a) (eq : h^2 = p^2+q^2-2*q*p*a) (hz : dist x (o+q • y) = h) :
    dist x (o+p • v) ≤ 2*h := by
  apply common_sphere _ _ _ hz
  have m := radial_formula o unitV unitU p q
  rw [vu,← eq] at m
  exact (sq_eq_sq₀ dist_nonneg ha).mp m

end

section

variable {X V S : Set E3} {A : E3 ≃ₗᵢ[ℝ] E3} {x v y w o : E3} {k p r : ℝ}

/-- A moved vector in a finite invariant set bounds the order of the turn. -/
lemma bounded_order (proper : LinearMap.det A.toLinearMap = 1)
    (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ))
    (m : A w ≠ w) (fs : S.Finite) (all : ∀ i : ℕ, (A^i) w ∈ S) :
    0 < orderOf A ∧ orderOf A ≤ S.ncard := by
  let n := S.ncard+1
  let f : Fin n → E3 := fun i => (A^i.val) w
  have collision : ¬ Function.Injective f := by
    intro one
    have sub : Set.range f ⊆ S := by
      rintro y ⟨i,rfl⟩
      exact all i.val
    have hi := Set.ncard_le_ncard sub fs
    rw [Set.ncard_range_of_injective one,Nat.card_fin] at hi
    exact Nat.not_succ_le_self _ hi
  have step (i j : Fin n) (lt : i < j) (eq : f i = f j) :
      0 < orderOf A ∧ orderOf A ≤ S.ncard := by
    have fix : (A^(j.val-i.val)) w = w := by
      apply (A^i.val).injective
      change ((A^i.val)*(A^(j.val-i.val))) w = (A^i.val) w
      rw [← pow_add,Nat.add_sub_of_le lt.le]
      exact eq.symm
    have e : A^(j.val-i.val) = 1 := by
      by_contra e
      exact no_return proper bad m e fix
    have d := orderOf_dvd_of_pow_eq_one e
    have l : 0 < j.val-i.val := Nat.sub_pos_of_lt lt
    exact ⟨Nat.pos_of_dvd_of_pos d l,(Nat.le_of_dvd l d).trans
      ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ j.isLt))⟩
  unfold Function.Injective at collision
  push Not at collision
  obtain ⟨i,j,e,d⟩ := collision
  rcases d.lt_or_gt with lt|lt
  · exact step i j lt e
  exact step j i lt e.symm

lemma finite_order (pack : IsPackingRadius X r) (h : A ∈ localRotations X 1 x)
    (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ)) (hy : y ∈ X)
    (d : dist y x ≤ 2) (move : A (y-x) ≠ y-x) :
    0 < orderOf A := by
  let S := (fun u : E3 => u-x) '' cluster X x 2
  have fs : S.Finite := (finite_part pack x 2).image _
  refine (bounded_order h.1 bad move fs ?_).1
  intro i
  refine ⟨_,steps h hy d i,?_⟩
  exact add_sub_cancel_left x _

end

section

open Submodule

variable {X V : Set E3} {A : E3 ≃ₗᵢ[ℝ] E3} {v w o : E3} {k p : ℝ}

lemma five_slots (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (hv : v ∈ V) (nv : ‖v‖ = 1) (pk : 0 < k) (lk : k < 1) :
    {w ∈ V | ⟪v,w⟫ = k}.ncard ≤ 5 := by
  let T := {w ∈ V | ⟪v,w⟫ = k}
  let U := (fun w : E3 => -w) '' T
  have f : T.Finite := fv.subset fun _ h => h.1
  have g : U.Finite := f.image _
  have e : U.ncard = T.ncard := Set.ncard_image_of_injective T neg_injective
  have un (w : E3) (hw : w ∈ U) : ⟪v,w⟫ = -k := by
    obtain ⟨t,ht,rfl⟩ := hw
    rw [inner_neg_right,ht.2]
  have dd : Disjoint T U := Set.disjoint_left.mpr (fun w t u => by
    linarith only [un w u,show ⟪v,w⟫ = k from t.2,pk])
  have ne : v ∉ T ∪ U := by
    intro h
    have a : ⟪v,v⟫ = 1 := by rw [real_inner_self_eq_norm_sq,nv]; norm_num
    rcases h with h|h
    · exact lk.ne (h.2.symm.trans a)
    linarith only [a,un v h,pk]
  have sub : insert v (T ∪ U) ⊆ V := by
    rintro y (rfl|t|⟨z,hz,rfl⟩)
    · exact hv
    · exact t.1
    exact neg z hz.1
  have le := Set.ncard_le_ncard sub fv
  rw [Set.ncard_insert_of_notMem ne (f.union g),Set.ncard_union_eq dd f g,e,count] at le
  change T.ncard ≤ 5
  omega

lemma moves_adjacent (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ))
    (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (axis : A v = v)
    (vw : ⟪v,w⟫ = k) (pk : 0 < k) (lk : k < 1) : A w ≠ w := by
  have n : v ≠ 0 := norm_ne_zero_iff.mp (by rw [nv]; norm_num)
  have nd : w ∉ ℝ ∙ v := by
    intro h
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp h
    rw [norm_smul,nv,mul_one,Real.norm_eq_abs] at nw
    rw [inner_smul_right,real_inner_self_eq_norm_sq,nv] at vw
    rcases abs_choice c with h|h <;> linarith
  intro f
  have two := sq_of_fixed n nd axis f
  exact positive_power bad (by decide : 1 ≤ 2) (by decide) two

lemma radial_turn_five (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ v ∈ V, ‖v‖ = 1)
    (pp : 0 < p) (bp : p ≤ 5/3)
    (rays : ∀ y ∈ X, dist y o ≤ p → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v)
    (shell : ∀ u ∈ V, o+p • u ∈ X) (hv : v ∈ V)
    (hw : w ∈ V) (vw : ⟪v,w⟫ = k) (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (h : A ∈ localRotations X 1 (o+p • v)) (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ))
    (axis : A v = v) : orderOf A = 5 := by
  have pk : 0 < k := by linarith
  have lk : k < 1 := by linarith
  have nv := unitV _ hv
  have nw := unitV _ hw
  have d : dist w v ≤ 6/5 := by
    have m : dist w v ^ 2 = 2-2*k := by
      rw [dist_comm,dist_eq_norm,norm_sub_sq_real,nv,nw,vw]; ring
    nlinarith only [m,k0,sq_nonneg (dist w v-6/5)]
  let S := {w ∈ V | ⟪v,w⟫ = k}
  have all (i : ℕ) : (A^i) w ∈ S := by
    have fix := pow_point A axis i
    have site := pull_move pp bp h i w (shell _ hw) d
    rw [map_sub,fix,add_sub_cancel] at site
    have n : ‖(A^i) w‖ = 1 := by rw [(A^i).norm_map,nw]
    obtain ⟨y,hy,eq⟩ := expressed_on_ray unitV (in_unit_ball pp rays) site n.le
    rw [n,one_smul] at eq
    refine ⟨eq.symm ▸ hy,?_⟩
    rw [← fix,(A^i).inner_map_map,vw]
  have b := five_slots fv count neg hv nv pk lk
  have fs : S.Finite := fv.subset fun _ e => e.1
  obtain ⟨pos,le⟩ := bounded_order h.1 bad (moves_adjacent bad nv nw axis vw pk lk) fs all
  have bd := le.trans b
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at bad
  omega

end

section

open Submodule

variable {V : Set E3} {v w x y b : E3} {k s t : ℝ}

lemma unit_pair (hv : ‖v‖ = 1) : ⟪v,v⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,hv,one_pow]

lemma parallel_unit (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (vw : ⟪v,w⟫ = 1) :
    w = v := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have a := norm_sub_sq_real v w
  rw [hv,hw,vw] at a
  nlinarith only [a]

lemma independent_unit (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (vw : ⟪v,w⟫ = k)
    (pk : 0 < k) (lk : k < 1) : w ∉ ℝ ∙ v := by
  intro h
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp h
  rw [norm_smul,hv,mul_one,Real.norm_eq_abs] at hw
  rw [inner_smul_right,unit_pair hv] at vw
  rcases abs_choice r with e|e <;> linarith

/-- Two distinct points in a section of the sphere with two independent
fixed inner products lie opposite one another around the plane projection. -/
lemma cut_midpoint (nv : v ≠ 0) (ind : w ∉ ℝ ∙ v)
    (pb : b ∈ ℝ ∙ v ⊔ ℝ ∙ w) (bv : ⟪v,b⟫ = s) (bw : ⟪w,b⟫ = t)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (ne : x ≠ y)
    (vx : ⟪v,x⟫ = s) (wx : ⟪w,x⟫ = t) (vy : ⟪v,y⟫ = s) (wy : ⟪w,y⟫ = t) :
    x + y = (2 : ℝ) • b := by
  have dv : ⟪x-y,v⟫ = 0 := by rw [real_inner_comm,inner_sub_right,vx,vy,sub_self]
  have dw : ⟪x-y,w⟫ = 0 := by rw [real_inner_comm,inner_sub_right,wx,wy,sub_self]
  have db : ⟪b,x-y⟫ = 0 := by
    have h : x-y ∈ (ℝ ∙ v ⊔ ℝ ∙ w)ᗮ := by
      rw [← inf_orthogonal]
      exact ⟨mem_orthogonal_singleton_iff_inner_left.mpr dv,
        mem_orthogonal_singleton_iff_inner_left.mpr dw⟩
    exact h b pb
  apply sub_eq_zero.mp
  apply perp_last nv ind dv dw (sub_ne_zero.mpr ne)
  · rw [real_inner_comm,inner_sub_right,inner_add_right,inner_smul_right,vx,vy,bv]
    ring
  · rw [real_inner_comm,inner_sub_right,inner_add_right,inner_smul_right,wx,wy,bw]
    ring
  rw [inner_sub_left,real_inner_smul_left,db,inner_add_left,inner_sub_right,
    inner_sub_right,unit_pair nx,unit_pair ny,real_inner_comm x y]
  ring

lemma small_section (nv : v ≠ 0) (ind : w ∉ ℝ ∙ v)
    (pb : b ∈ ℝ ∙ v ⊔ ℝ ∙ w) (bv : ⟪v,b⟫ = s) (bw : ⟪w,b⟫ = t)
    (fv : V.Finite) (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (vx : ∀ z ∈ V, ⟪v,z⟫ = s) (wx : ∀ z ∈ V, ⟪w,z⟫ = t) :
    V.ncard ≤ 2 := by
  by_cases thin : V.ncard ≤ 1
  · omega
  obtain ⟨u,l,hu,hl,ne⟩ := (Set.one_lt_ncard_iff fv).mp (lt_of_not_ge thin)
  have uniq (z : E3) (hz : z ∈ V) (nz : u ≠ z) : u + z = (2:ℝ) • b :=
    cut_midpoint nv ind pb bv bw (unitV _ hu) (unitV _ hz) nz (vx _ hu)
      (wx _ hu) (vx _ hz) (wx _ hz)
  have sub : V ⊆ insert u {l} := by
    intro z hz
    by_cases h : u = z
    · exact Or.inl h.symm
    exact Or.inr (add_left_cancel ((uniq z hz h).trans (uniq l hl ne).symm))
  have le := Set.ncard_le_ncard sub (Set.finite_singleton l |>.insert u)
  have bd := Set.ncard_insert_le u {l}
  rw [Set.ncard_singleton] at bd
  omega

end

section

open Submodule

variable {V : Set E3} {v w : E3} {k : ℝ}

lemma five_neighbors (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (hv : v ∈ V) : 5 ≤ {w ∈ V | ⟪v,w⟫ = k}.ncard := by
  let T := {w ∈ V | ⟪v,w⟫ = k}
  let U := (fun w : E3 => -w) '' T
  have f : T.Finite := fv.subset fun _ h => h.1
  have g : U.Finite := f.image _
  have e : U.ncard = T.ncard := Set.ncard_image_of_injective T neg_injective
  have sub : V ⊆ insert v (insert (-v) (T ∪ U)) := by
    intro z hz
    rcases angles _ hv _ hz with a|a|a|a
    · exact Or.inl (parallel_unit (unitV _ hv) (unitV _ hz) a)
    · have r := parallel_unit (unitV _ hv) (show ‖-z‖ = 1 by rw [norm_neg,unitV _ hz])
        (by rw [inner_neg_right,a,neg_neg])
      exact Or.inr (Or.inl (by rw [← r,neg_neg]))
    · exact Or.inr (Or.inr (Or.inl ⟨hz,a⟩))
    exact Or.inr (Or.inr (Or.inr ⟨-z,⟨neg _ hz,by rw [inner_neg_right,a,neg_neg]⟩,neg_neg z⟩))
  have le := Set.ncard_le_ncard sub (((f.union g).insert (-v)).insert v)
  have i := Set.ncard_insert_le v (insert (-v) (T ∪ U))
  have j := Set.ncard_insert_le (-v) (T ∪ U)
  have l := Set.ncard_union_le T U
  change 5 ≤ T.ncard
  omega

/-- Each edge belongs to at least two triangular faces. Within the five
neighbors of v the cut on the opposite side from w has size at most two. -/
lemma edge_pair (fv : V.Finite) (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (hv : v ∈ V) (hw : w ∈ V) (vw : ⟪v,w⟫ = k) (pk : 0 < k) (lk : k < 1)
    (cnt : 5 ≤ {z ∈ V | ⟪v,z⟫ = k}.ncard) :
    ∃ x y : E3, (x ∈ V ∧ ⟪v,x⟫ = k) ∧ ⟪w,x⟫ = k ∧
      (y ∈ V ∧ ⟪v,y⟫ = k) ∧ ⟪w,y⟫ = k ∧ x ≠ y := by
  let N := {z ∈ V | ⟪v,z⟫ = k}
  let T := {z ∈ N | ⟪w,z⟫ = k}
  let U := {z ∈ N | ⟪w,z⟫ = -k}
  have n : N.Finite := fv.subset fun _ h => h.1
  have f : T.Finite := n.subset fun _ h => h.1
  have g : U.Finite := n.subset fun _ h => h.1
  have nv := unitV _ hv
  have nw := unitV _ hw
  have sd : V ⊇ N := fun _ h => h.1
  let b := (k/(1-k)) • (v-w)
  have pb : b ∈ ℝ ∙ v ⊔ ℝ ∙ w :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _
      ((show (ℝ ∙ v) ≤ (ℝ ∙ v ⊔ ℝ ∙ w) from le_sup_left) (mem_span_singleton_self v))
      ((show (ℝ ∙ w) ≤ (ℝ ∙ v ⊔ ℝ ∙ w) from le_sup_right) (mem_span_singleton_self w)))
  have d : 1-k ≠ 0 := sub_ne_zero.mpr lk.ne'
  have bv : ⟪v,b⟫ = k := by
    unfold b
    rw [inner_smul_right,inner_sub_right,unit_pair nv,vw,div_mul_cancel₀ _ d]
  have bw : ⟪w,b⟫ = -k := by
    unfold b
    rw [inner_smul_right,inner_sub_right,unit_pair nw,real_inner_comm v w,vw,
      ← neg_sub 1 k,mul_neg,div_mul_cancel₀ _ d]
  have bnd := small_section (norm_ne_zero_iff.mp (by rw [nv]; norm_num))
    (independent_unit nv nw vw pk lk) pb bv bw g (fun z hz => unitV _ (sd hz.1))
    (fun _ h => h.1.2) (fun _ h => h.2)
  have sub : N ⊆ insert w (T ∪ U) := by
    intro z hz
    rcases angles _ hw _ hz.1 with a|a|a|a
    · exact Or.inl (parallel_unit nw (unitV _ hz.1) a)
    · have r := parallel_unit nw (show ‖-z‖ = 1 by rw [norm_neg,unitV _ hz.1])
        (by rw [inner_neg_right,a,neg_neg])
      rw [← r,inner_neg_right,hz.2] at vw
      linarith
    · exact Or.inr (Or.inl ⟨hz,a⟩)
    exact Or.inr (Or.inr ⟨hz,a⟩)
  have m := Set.ncard_le_ncard sub ((f.union g).insert w)
  have t := Set.ncard_union_le T U
  have i := Set.ncard_insert_le w (T ∪ U)
  change 5 ≤ N.ncard at cnt
  obtain ⟨x,y,xh,yh,ne⟩ := (Set.one_lt_ncard_iff f).mp (by omega)
  exact ⟨x,y,xh.1,xh.2,yh.1,yh.2,ne⟩

end

section

open Submodule

variable {v w z x y : E3} {k c : ℝ}

/-- Resolve an arbitrary vector along three orthogonal directions. -/
lemma orthogonal_identity (nv : ⟪v,v⟫ = 1) (nw : 0 < ⟪w,w⟫) (nz : 0 < ⟪z,z⟫)
    (wv : ⟪w,v⟫ = 0) (zv : ⟪z,v⟫ = 0) (zw : ⟪z,w⟫ = 0) (q : E3) :
    ‖q‖^2 = ⟪q,v⟫^2 + ⟪q,w⟫^2 / ⟪w,w⟫ + ⟪q,z⟫^2 / ⟪z,z⟫ := by
  have hv : v ≠ 0 := fun h => by rw [h,inner_zero_left] at nv; norm_num at nv
  have hw : w ≠ 0 := fun h => by rw [h,inner_zero_left] at nw; exact lt_irrefl _ nw
  have hz : z ≠ 0 := fun h => by rw [h,inner_zero_left] at nz; exact lt_irrefl _ nz
  let d := q - ⟪q,v⟫ • v - (⟪q,w⟫ / ⟪w,w⟫) • w - (⟪q,z⟫ / ⟪z,z⟫) • z
  have vw : ⟪v,w⟫ = 0 := (real_inner_comm w v).trans wv
  have vz : ⟪v,z⟫ = 0 := (real_inner_comm z v).trans zv
  have wz : ⟪w,z⟫ = 0 := (real_inner_comm z w).trans zw
  have zero : d = 0 := by
    apply perp_last hv (not_multiple v w wv hw) zv zw hz
    all_goals
      simp only [d,inner_sub_left,real_inner_smul_left,nv,wv,zv,zw,vw,vz,wz,mul_zero,
        mul_one,sub_zero,div_mul_cancel₀ _ nw.ne',div_mul_cancel₀ _ nz.ne',sub_self]
  have e : ⟪q,d⟫ = 0 := by rw [zero,inner_zero_right]
  simp only [d,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq q] at e
  linear_combination e

lemma edge_reflection (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (vw : ⟪v,w⟫ = k)
    (pk : 0 < k) (lk : k < 1) (ck : c*(1+k) = k)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (ne : x ≠ y)
    (vx : ⟪v,x⟫ = k) (wx : ⟪w,x⟫ = k) (vy : ⟪v,y⟫ = k) (wy : ⟪w,y⟫ = k) :
    x+y = (2:ℝ) • (c • (v+w)) := by
  apply cut_midpoint (norm_ne_zero_iff.mp (by rw [nv]; norm_num))
    (independent_unit nv nw vw pk lk) _ _ _ nx ny ne vx wx vy wy
  · exact Submodule.smul_mem _ _ (Submodule.add_mem _
      ((show (ℝ ∙ v) ≤ (ℝ ∙ v ⊔ ℝ ∙ w) from le_sup_left) (mem_span_singleton_self v))
      ((show (ℝ ∙ w) ≤ (ℝ ∙ v ⊔ ℝ ∙ w) from le_sup_right) (mem_span_singleton_self w)))
  · rw [inner_smul_right,inner_add_right,unit_pair nv,vw,ck]
  · rw [inner_smul_right,inner_add_right,unit_pair nw,real_inner_comm v w,vw,add_comm k,ck]

lemma face_frame (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (nx : ‖x‖ = 1)
    (vw : ⟪v,w⟫ = k) (vx : ⟪v,x⟫ = k) (wx : ⟪w,x⟫ = k)
    (d : 0 < 1-k^2) (e : 0 < 1-2*k*c) (ck : c*(1+k) = k) (q : E3) :
    ‖q‖^2 = ⟪q,v⟫^2 + (⟪q,w⟫-k*⟪q,v⟫)^2/(1-k^2) +
      (⟪q,x⟫-c*(⟪q,v⟫+⟪q,w⟫))^2/(1-2*k*c) := by
  let m := w-k • v
  let n := x-c • (v+w)
  have mv : ⟪m,v⟫ = 0 := by
    rw [show m = w-k • v from rfl,inner_sub_left,real_inner_smul_left,
      real_inner_comm v w,unit_pair nv,vw]; ring
  have mm : ⟪m,m⟫ = 1-k^2 := by
    calc
      _ = ⟪m,w⟫ - k*⟪m,v⟫ := by
        change ⟪m,w-k • v⟫ = _
        rw [inner_sub_right,inner_smul_right]
      _ = _ := by
        rw [mv,mul_zero,sub_zero]; unfold m
        rw [inner_sub_left,real_inner_smul_left,unit_pair nw,vw]; ring
  have nv' : ⟪n,v⟫ = 0 := by
    unfold n
    rw [real_inner_comm,inner_sub_right,inner_smul_right,inner_add_right,
      unit_pair nv,vw,vx,ck,sub_self]
  have nw' : ⟪n,w⟫ = 0 := by
    unfold n
    rw [real_inner_comm,inner_sub_right,inner_smul_right,inner_add_right,
      unit_pair nw,real_inner_comm v w,vw,wx,add_comm k,ck,sub_self]
  have nm : ⟪n,m⟫ = 0 := by unfold m; rw [inner_sub_right,inner_smul_right,nv',nw']; ring
  have nn : ⟪n,n⟫ = 1-2*k*c := by
    calc
      _ = ⟪n,x⟫-c*(⟪n,v⟫+⟪n,w⟫) := by
        change ⟪n,x-c • (v+w)⟫ = _
        rw [inner_sub_right,inner_smul_right,inner_add_right]
      _ = _ := by
        rw [nv',nw']
        unfold n
        rw [inner_sub_left,real_inner_smul_left,inner_add_left,unit_pair nx,vx,wx]
        ring
  have r := orthogonal_identity (unit_pair nv) (show 0 < ⟪m,m⟫ by rw [mm]; exact d)
    (show 0 < ⟪n,n⟫ by rw [nn]; exact e) mv nv' nm q
  rw [mm,nn] at r
  simpa only [m,n,inner_sub_right,inner_smul_right,inner_add_right] using r

end

section

variable {k c : ℝ}

lemma face_coefficients (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (ck : c*(1+k) = k) : 308/1000 ≤ c ∧ c ≤ 31/100 ∧ 72/100 ≤ 1-2*k*c := by
  have l : 308/1000 ≤ c := by
    by_contra! bad
    nlinarith only [ck,k0,mul_lt_mul_of_pos_right bad (show 0 < 1+k by linarith)]
  have h : c ≤ 31/100 := by
    by_contra! bad
    nlinarith only [ck,k1,mul_lt_mul_of_pos_right bad (show 0 < 1+k by linarith)]
  have u := mul_le_mul k1 h (by linarith : 0 ≤ c) (by norm_num : (0:ℝ) ≤ 448/1000)
  exact ⟨l,h,by linarith only [u]⟩

lemma face_slack (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (ck : c*(1+k) = k) {P Q T : ℝ}
    (upper : Q ≤ P) (low : 0 ≤ T) (high : T ≤ Q-c*(P+Q)) :
    0 ≤ P ∧ 0 ≤ Q-k*P ∧ Q-k*P ≤ 553/1000*P ∧ T ≤ 692/1000*(Q-k*P) := by
  obtain ⟨a,b,_⟩ := face_coefficients k0 k1 ck
  have m : Q-c*(P+Q) = (1-c)*(Q-k*P) := by linear_combination -P * ck
  rw [m] at high
  have d : 0 ≤ Q-k*P := nonneg_of_mul_nonneg_right (low.trans high) (by linarith : 0 < 1-c)
  have r : 0 ≤ P := nonneg_of_mul_nonneg_right
    (show 0 ≤ (1-k)*P by linarith only [upper,d]) (by linarith : 0 < 1-k)
  refine ⟨r,d,?_,high.trans ?_⟩
  · nlinarith only [upper,mul_le_mul_of_nonneg_right k0 r]
  exact mul_le_mul_of_nonneg_right (by linarith) d

lemma frame_estimate (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (ck : c*(1+k) = k) (sq : 5*k^2 = 1) {P D T L : ℝ}
    (tp : 0 ≤ T) (ht : T ≤ 692/1000*D)
    (frame : L^2 = P^2+D^2/(1-k^2)+T^2/(1-2*k*c)) :
    L^2 ≤ P^2+23/12*D^2 := by
  have u := (face_coefficients k0 k1 ck).2.2
  have z : T^2/(1-2*k*c) ≤ 2/3*D^2 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-2*k*c)).mpr
    nlinarith only [pow_le_pow_left₀ tp ht 2,sq_nonneg D,
      mul_le_mul_of_nonneg_left u (sq_nonneg D)]
  rw [show 1-k^2 = 4/5 by linarith only [sq]] at frame
  linarith only [frame,z]

lemma frame_consequences {P D L : ℝ} (pp : 0 ≤ P)
    (dp : 0 ≤ D) (db : D ≤ 553/1000*P) (est : L^2 ≤ P^2+23/12*D^2) :
    794/1000 * L ≤ P ∧ (0 < D → L < P+2/3*D) := by
  constructor
  · by_contra! h
    nlinarith only [est,pow_le_pow_left₀ dp db 2,sq_nonneg P,pow_lt_pow_left₀ h pp
      (by decide : (2:ℕ) ≠ 0)]
  intro pos
  have inc : 0 < P := by linarith only [pos,db]
  by_contra! bad
  nlinarith only [est,pow_le_pow_left₀ (by positivity : 0 ≤ P+2/3*D) bad 2,
    mul_le_mul_of_nonneg_right db dp,mul_pos inc pos]

end

section

variable {V : Set E3} {v w x y q : E3} {k c a : ℝ}

lemma radial_eq (nv : ‖v‖ = 1) (pp : 0 ≤ ⟪q,v⟫)
    (h : ‖q‖^2 ≤ ⟪q,v⟫^2) : q = ⟪q,v⟫ • v := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have r := norm_sub_sq_real q (⟪q,v⟫ • v)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg pp,nv,inner_smul_right] at r
  nlinarith only [h,r]

lemma face_strict {P Q L Z : ℝ} (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (ck : c*(1+k) = k) (eq : 3*a^2 = 1+2*k) (larger : c*(P+Q) ≤ Z)
    (dp : 0 < Q-k*P) (bound : L < P+2/3*(Q-k*P)) :
    3*a*(a*L) < P+Q+Z := by
  have g : 0 < 1+c-2/3*(1+2*k) := by linarith only [k1,(face_coefficients k0 k1 ck).1]
  have id : P+Q+c*(P+Q) = (1+2*k)*P + (1+c)*(Q-k*P) := by
    linear_combination P * ck
  have u := mul_lt_mul_of_pos_left bound (show 0 < 1+2*k by linarith)
  have ed : (3*a^2)*L = (1+2*k)*L := by rw [eq]
  linarith only [u,mul_pos g dp,id,larger,ed]

set_option maxHeartbeats 500000 in
lemma selected_face (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (sq : 5*k^2 = 1) (eq : 3*a^2 = 1+2*k)
    (nv : ‖v‖ = 1) (nw : ‖w‖ = 1)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (ne : x ≠ y)
    (vw : ⟪v,w⟫ = k) (vx : ⟪v,x⟫ = k) (wx : ⟪w,x⟫ = k)
    (vy : ⟪v,y⟫ = k) (wy : ⟪w,y⟫ = k)
    (h₁ : ⟪q,w⟫ ≤ ⟪q,v⟫) (h₂ : ⟪q,x⟫ ≤ ⟪q,w⟫) (h₃ : ⟪q,y⟫ ≤ ⟪q,x⟫) :
    794/1000*‖q‖ ≤ ⟪q,v⟫ ∧
      ((∃ b : ℝ, 0 ≤ b ∧ q = b • v) ∨ 3*a*(a*‖q‖) < ⟪q,v⟫+⟪q,w⟫+⟪q,x⟫) := by
  let c := k/(1+k)
  have ck : c*(1+k) = k := div_mul_cancel₀ _ (by linarith)
  have pair := edge_reflection nv nw vw (by linarith) (by linarith) ck nx ny ne vx wx vy wy
  have combine := congrArg (fun l => ⟪q,l⟫) pair
  simp only [inner_smul_right,inner_add_right] at combine
  have lo : 0 ≤ ⟪q,x⟫-c*(⟪q,v⟫+⟪q,w⟫) := by linarith only [h₃,combine]
  obtain ⟨pp,dp,db,s⟩ := face_slack k0 k1 ck h₁ lo (by linarith only [h₂])
  have frame := face_frame nv nw nx vw vx wx (by linarith only [sq])
    (by linarith only [(face_coefficients k0 k1 ck).2.2]) ck q
  have est := frame_estimate k0 k1 ck sq lo s frame
  obtain ⟨weak,strong⟩ := frame_consequences pp dp db est
  refine ⟨weak,?_⟩
  rcases dp.eq_or_lt with zero|pos
  · rw [← zero] at est
    exact Or.inl ⟨_,pp,radial_eq nv pp (by linarith only [est])⟩
  exact Or.inr (face_strict k0 k1 ck eq (sub_nonneg.mp lo) pos (strong pos))

end

section

variable {V : Set E3} {v : E3} {k a : ℝ}

/-- A neighbor maximizing the functional, and the better of the two
adjacent faces, give simultaneous supports at a local maximum. -/
lemma select_wedge (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000) (sq : 5*k^2 = 1)
    (eq : 3*a^2 = 1+2*k) (hv : v ∈ V) (q : E3) :
    ∃ w ∈ V, ∃ x ∈ V, ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧
      (⟪q,w⟫ ≤ ⟪q,v⟫ → 794/1000*‖q‖ ≤ ⟪q,v⟫ ∧
      ((∃ b : ℝ, 0 ≤ b ∧ q = b • v) ∨ 3*a*(a*‖q‖) < ⟪q,v⟫+⟪q,w⟫+⟪q,x⟫)) := by
  let N := {w ∈ V | ⟪v,w⟫ = k}
  have cnt := five_neighbors fv count neg unitV angles hv
  have f : N.Finite := fv.subset fun _ h => h.1
  have ne : N.Nonempty := (Set.ncard_pos f).mp (lt_of_lt_of_le (by decide : 0 < 5) cnt)
  obtain ⟨w,hw,top⟩ := Set.exists_max_image N (fun t => ⟪q,t⟫) f ne
  obtain ⟨x,y,hx,wx,hy,wy,xy⟩ := edge_pair fv unitV angles hv hw.1 hw.2
    (by linarith) (by linarith) cnt
  rcases le_total ⟪q,y⟫ ⟪q,x⟫ with h|h
  · exact ⟨w,hw.1,x,hx.1,hw.2,hx.2,wx,fun le =>
      selected_face k0 k1 sq eq (unitV _ hv) (unitV _ hw.1) (unitV _ hx.1) (unitV _ hy.1)
        xy hw.2 hx.2 wx hy.2 wy le (top _ hx) h⟩
  exact ⟨w,hw.1,y,hy.1,hw.2,hy.2,wy,fun le =>
      selected_face k0 k1 sq eq (unitV _ hv) (unitV _ hw.1) (unitV _ hy.1) (unitV _ hx.1)
        xy.symm hw.2 hy.2 wy hx.2 wx le (top _ hy) h⟩

end

section

variable {V F : Set E3} {v w x z : E3} {k a : ℝ}

lemma normal_finite (fv : V.Finite) (defF : ∀ u, u ∈ F ↔ ∃ v ∈ V, ∃ w ∈ V, ∃ x ∈ V,
      ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧ u = (3*a)⁻¹ • (v+w+x)) :
    F.Finite := by
  refine ((fv.prod (fv.prod fv)).image
    (fun t : E3 × E3 × E3 => (3*a)⁻¹ • (t.1+t.2.1+t.2.2))).subset ?_
  intro u hu
  obtain ⟨v,hv,w,hw,x,hx,_,_,_,rfl⟩ := (defF u).mp hu
  exact ⟨(v,w,x),⟨hv,hw,hx⟩,rfl⟩

lemma normal_value (z : E3) (pa : 0 < a) (v w x : E3) :
    3*a*⟪z,(3*a)⁻¹ • (v+w+x)⟫ = ⟪z,v⟫+⟪z,w⟫+⟪z,x⟫ := by
  rw [inner_smul_right,inner_add_right,inner_add_right,← mul_assoc,
    mul_inv_cancel₀ (by positivity : 3*a ≠ 0),one_mul]

lemma normal_hits (pa : 0 < a) (eq : 3*a^2 = 1+2*k)
    (nv : ‖v‖ = 1) (vw : ⟪v,w⟫ = k) (vx : ⟪v,x⟫ = k) :
    ⟪v,(3*a)⁻¹ • (v+w+x)⟫ = a := by
  apply mul_left_cancel₀ (show 3*a ≠ 0 by positivity)
  rw [normal_value _ pa,unit_pair nv,vw,vx]
  linarith only [eq]

lemma normal_unit (pa : 0 < a) (eq : 3*a^2 = 1+2*k)
    (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) (nx : ‖x‖ = 1)
    (vw : ⟪v,w⟫ = k) (vx : ⟪v,x⟫ = k) (wx : ⟪w,x⟫ = k) :
    ‖(3*a)⁻¹ • (v+w+x)‖ = 1 := by
  have m : ‖v+w+x‖ = 3*a := by
    have h := norm_add_sq_real (v+w) x
    rw [norm_add_sq_real v w,inner_add_left,nv,nw,nx,vw,vx,wx] at h
    nlinarith only [h,eq,norm_nonneg (v+w+x),pa]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (3*a)⁻¹),m,
    inv_mul_cancel₀ (by positivity : 3*a ≠ 0)]

lemma vertex_upper (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (pk : 0 < k) (hz : z ∈ V) (hv : v ∈ V) (ne : v ≠ z) : ⟪z,v⟫ ≤ k := by
  rcases angles _ hz _ hv with h|h|h|h
  · exact (ne (parallel_unit (unitV _ hz) (unitV _ hv) h)).elim
  all_goals linarith

lemma normal_upper (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (pk : 0 < k) (lk : k < 1) (pa : 0 < a) (eq : 3*a^2 = 1+2*k)
    (hz : z ∈ V) (hv : v ∈ V) (hw : w ∈ V) (hx : x ∈ V)
    (vw : ⟪v,w⟫ = k) (vx : ⟪v,x⟫ = k) (wx : ⟪w,x⟫ = k) :
    ⟪z,(3*a)⁻¹ • (v+w+x)⟫ ≤ a := by
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 3*a)).mp
  rw [normal_value _ pa]
  by_cases h : v = z
  · subst z
    rw [unit_pair (unitV _ hv),vw,vx]; linarith only [eq]
  by_cases i : w = z
  · subst z
    rw [unit_pair (unitV _ hw),real_inner_comm v w,vw,wx]; linarith only [eq]
  by_cases j : x = z
  · subst z
    rw [unit_pair (unitV _ hx),real_inner_comm v x,real_inner_comm w x,vx,wx]
    linarith only [eq]
  linarith only [vertex_upper unitV angles pk hz hv h,vertex_upper unitV angles pk hz hw i,
    vertex_upper unitV angles pk hz hx j,eq,lk]

end

section

variable {X V F : Set E3} {o z : E3} {a q h p s r : ℝ}

/-- A strict face support at any point off the six lines gives a
strict radial exclusion, even when the inner contact is the smaller root. -/
lemma free_radii (P : E3 → Prop)
    (pa : 0 < a) (unitF : ∀ u ∈ F, ‖u‖ = 1)
    (strong : ∀ w, ¬ P w → ∃ u ∈ F, a*dist w o < ⟪w-o,u⟫)
    (pq : 0 < q)
    (minq : ∀ y ∈ X, ∀ u ∈ F, h ≤ dist y (o+q • u))
    (ph : 0 ≤ h) (eq : h^2 = p^2+q^2-2*q*p*a)
    (early : ∀ t : ℝ, 0 < t → t < q → ∃ b : ℝ, ∀ y ∈ X, ∀ u ∈ F,
      b^2+t^2-2*t*b*a ≤ dist y (o+t • u)^2)
    (hz : z ∈ X) (off : ¬ P z) (pos : 0 < dist z o) :
    p < dist z o ∧ 2*a*q-p < dist z o := by
  obtain ⟨u,hu,du⟩ := strong z off
  have big := closer_than_line o z (unitF u hu) pq du
  have d := pow_le_pow_left₀ ph (minq z hz u hu) 2
  rw [eq] at d
  apply above_roots _ (d.trans_lt big)
  by_contra! n
  let t := dist z o / a
  have small : t ≤ q := (div_le_iff₀ pa).mpr (by rwa [mul_comm])
  have atq : t*a = dist z o := div_mul_cancel₀ _ pa.ne'
  have win : ∃ b : ℝ, b^2+t^2-2*t*b*a ≤ dist z (o+t • u)^2 := by
    rcases small.eq_or_lt with h|h
    · rw [h]
      exact ⟨p,d⟩
    obtain ⟨b,hb⟩ := early t (div_pos pos pa) h
    exact ⟨b,hb z hz u hu⟩
  obtain ⟨b,m⟩ := win
  have closer := m.trans_lt (closer_than_line o z (unitF u hu) (div_pos pos pa) du)
  rw [← atq] at closer
  linarith only [closer,sq_nonneg (b-t*a)]

lemma contact_begins (P : E3 → Prop) (o : E3) (a s : ℝ)
    (v : E3) (hv : ‖v‖ = 1) (init : o+s • v ∈ X) (ps : 0 < s)
    (pa : 0 < a) (ca : a ≤ 4/5) (gap : ∀ w ∈ X, ¬ P w → s < a*dist w o)
    (hz : z ∈ X) (best : ∀ y ∈ X, dist z o ≤ dist y o) : P z := by
  by_contra off
  have d := best _ init
  rw [probe_norm _ hv ps.le] at d
  nlinarith only [gap z hz off, mul_le_mul_of_nonneg_left d pa.le,
    mul_le_mul_of_nonneg_right ca ps.le,ps]

lemma contact_ends (P : E3 → Prop) (o : E3)
    (rays : ∀ z, P z → ∃ v ∈ V, ∃ p : ℝ, 0 ≤ p ∧ z = o+p • v)
    (unitV : ∀ v ∈ V, ‖v‖ = 1) (unitF : ∀ u ∈ F, ‖u‖ = 1)
    (dual : ∀ v ∈ V, ∀ u ∈ F, ⟪v,u⟫ ≤ a)
    (pa : 0 < a) (ca : a ≤ 4/5) (z : E3) (u : E3) (hu : u ∈ F)
    (near : dist z (o+(2:ℝ) • u) ≤ 1) : ¬ P z := by
  intro onray
  obtain ⟨v,hv,p,hp,rfl⟩ := rays z onray
  have lo := radial_bound o (unitV v hv) (unitF u hu) hp (by norm_num : (0:ℝ) ≤ 2) (dual v hv u hu)
  have b := (ray_cost_floor p hp (by norm_num : (0:ℝ) ≤ 2) pa ca).trans lo
  linarith only [b,pow_le_pow_left₀ dist_nonneg near 2]

end

section

variable {X V F : Set E3} {r a s : ℝ}

set_option maxHeartbeats 800000 in
/-- First exterior contact. The scale q is chosen simultaneously over
all probes. The resulting empty balls have a common radius at most one,
with a contact on a ray at a positive, bounded radius p. Every site
outside the rays is strictly beyond both radial roots. -/
theorem first_contact (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (o : E3) (P : E3 → Prop)
    (rays : ∀ z, P z → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ z = o+b • v)
    (unitV : ∀ v ∈ V, ‖v‖ = 1) (ff : F.Finite) (unitF : ∀ u ∈ F, ‖u‖ = 1)
    (pa : 0 < a) (ca : a ≤ 4/5)
    (dual : ∀ v ∈ V, ∀ u ∈ F, ⟪v,u⟫ ≤ a)
    (touch : ∀ v ∈ V, ∃ u ∈ F, ⟪v,u⟫ = a)
    (strong : ∀ w, ¬ P w → ∃ u ∈ F, a*dist w o < ⟪w-o,u⟫)
    (ps : 0 < s) (init : ∃ v ∈ V, o+s • v ∈ X)
    (gap : ∀ w ∈ X, ¬ P w → s < a*dist w o) :
    ∃ p q h : ℝ, 0 < p ∧ p ≤ 5/3 ∧ 0 < q ∧ q ≤ 5/3 ∧ 0 ≤ h ∧ h ≤ 1 ∧ h < q ∧
      h^2 = p^2+q^2-2*q*p*a ∧ (∃ v ∈ V, o+p • v ∈ X) ∧
      (∀ y ∈ X, ∀ u ∈ F, h ≤ dist y (o+q • u)) ∧
      (∃ z ∈ X, ∃ u ∈ F, ¬ P z ∧ dist z (o+q • u) = h) ∧
      ∀ y ∈ X, ¬ P y → p < dist y o ∧ 2*a*q-p < dist y o := by
  obtain ⟨v,hv,sv⟩ := init
  obtain ⟨u,hu,vu⟩ := touch v hv
  obtain ⟨q,h,pq,_,ph,h1,empty,off,⟨w,hw,f,hf,onW,dw⟩,before⟩ :=
    probe_tie pack cover o ff ⟨u,hu⟩ unitF P
      (fun _ hx => contact_begins P o a s v (unitV _ hv) sv ps pa ca gap hx)
      (fun z _ => contact_ends P o rays unitV unitF dual pa ca z)
  have cost (b : ℝ) (v : E3) (hv : v ∈ V) (hb : o+b • v ∈ X) :
      h^2 ≤ b^2+q^2-2*q*b*a := by
    obtain ⟨l,hl,e⟩ := touch v hv
    have m := pow_le_pow_left₀ ph (empty _ hb l hl) 2
    rw [radial_formula o (unitV _ hv) (unitF _ hl),e] at m
    exact m
  have short : h < q := by
    obtain ⟨z,hz,t,ht,n,d⟩ := off
    have bd : dist z o ≤ h+q := by
      simpa only [d,probe_norm o (unitF t ht) pq.le] using dist_triangle z (o+q • t) o
    exact strict_shell pa ca ps pq.le (cost s v hv sv)
      ((gap _ hz n).trans_le (mul_le_mul_of_nonneg_left bd pa.le))
  obtain ⟨k,hk,p,pp,rfl⟩ := rays w onW
  have eq : h^2 = p^2+q^2-2*q*p*a := by
    apply le_antisymm (cost p k hk hw)
    have d := radial_bound o (unitV k hk) (unitF f hf) pp pq.le (dual k hk f hf)
    rwa [dw] at d
  have pos : 0 < p := by
    rcases pp.eq_or_lt with e|e
    · rw [← e] at eq
      nlinarith only [eq,short,ph]
    exact e
  obtain ⟨small,small'⟩ := ray_cost_bound pp pq.le pa ca eq ph h1
  refine ⟨p,q,h,pos,small,pq,small',ph,h1,short,eq,⟨k,hk,hw⟩,empty,off,?_⟩
  intro y hy ny
  have py := pos_of_mul_pos_right (ps.trans (gap y hy ny)) pa.le
  refine free_radii P pa unitF strong pq empty ph eq ?_ hy ny py
  intro t pt lt
  obtain ⟨z,hz,m,hm,hp,mn⟩ := before t pt.le lt
  obtain ⟨w,hw,b,pb,rfl⟩ := rays z hp
  refine ⟨b,?_⟩
  intro l hl i hi
  exact (radial_bound o (unitV w hw) (unitF m hm) pb pt.le
    (dual w hw m hm)).trans (pow_le_pow_left₀ dist_nonneg (mn l hl i hi) 2)

end

section

variable {V F : Set E3} {k a : ℝ}

theorem dual_geometry (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000) (sq : 5*k^2 = 1)
    (pa : 0 < a) (eq : 3*a^2 = 1+2*k) (defF : ∀ u, u ∈ F ↔ ∃ v ∈ V, ∃ w ∈ V, ∃ x ∈ V,
      ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧ u = (3*a)⁻¹ • (v+w+x)) (o : E3) :
    (∀ v ∈ V, ∀ q : E3, ⟪q,v⟫ < 794/1000 * ‖q‖ →
      ∃ w ∈ V, ⟪v,w⟫ = k ∧ ⟪q,v⟫ < ⟪q,w⟫) ∧
    (∀ v ∈ V, ∃ w ∈ V, ⟪v,w⟫ = k) ∧
    (∀ u ∈ F, ‖u‖ = 1) ∧
    (∀ v ∈ V, ∀ u ∈ F, ⟪v,u⟫ ≤ a) ∧
    (∀ v ∈ V, ∃ u ∈ F, ⟪v,u⟫ = a) ∧
    (∀ z, ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ z = o+b • v) →
      ∃ u ∈ F, a*dist z o < ⟪z-o,u⟫) := by
  have wedge := fun v hv => select_wedge fv count neg unitV angles k0 k1 sq eq (v := v) hv
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro v hv q small
    obtain ⟨w,hw,_,_,vw,_,_,b⟩ := wedge v hv q
    exact ⟨w,hw,vw,lt_of_not_ge fun h => small.not_ge (b h).1⟩
  · intro v hv
    obtain ⟨w,hw,_,_,vw,_⟩ := wedge v hv v
    exact ⟨w,hw,vw⟩
  · intro u hu
    obtain ⟨v,hv,w,hw,x,hx,vw,vx,wx,rfl⟩ := (defF u).mp hu
    exact normal_unit pa eq (unitV _ hv) (unitV _ hw) (unitV _ hx) vw vx wx
  · intro z hz u hu
    obtain ⟨v,hv,w,hw,x,hx,vw,vx,wx,rfl⟩ := (defF u).mp hu
    exact normal_upper unitV angles (by linarith) (by linarith) pa eq hz hv hw hx vw vx wx
  · intro v hv
    obtain ⟨w,hw,x,hx,vw,vx,wx,_⟩ := wedge v hv v
    exact ⟨_,(defF _).mpr ⟨v,hv,w,hw,x,hx,vw,vx,wx,rfl⟩,
      normal_hits pa eq (unitV _ hv) vw vx⟩
  intro z off
  have n := (Set.ncard_pos fv).mp (by omega)
  obtain ⟨v,hv,maxv⟩ := Set.exists_max_image V (fun t => ⟪z-o,t⟫) fv n
  obtain ⟨w,hw,x,hx,vw,vx,wx,res⟩ := wedge v hv (z-o)
  rcases (res (maxv _ hw)).2 with ⟨b,pb,d⟩|d
  · exact (off ⟨v,hv,b,pb,by rw [← d,add_comm,sub_add_cancel]⟩).elim
  refine ⟨_,(defF _).mpr ⟨v,hv,w,hw,x,hx,vw,vx,wx,rfl⟩,?_⟩
  apply (mul_lt_mul_iff_right₀ (by positivity : 0 < 3*a)).mp
  rw [dist_eq_norm,normal_value _ pa]
  exact d

end

section

variable {X : Set E3} {r : ℝ} {A : E3 ≃ₗᵢ[ℝ] E3} {v x y a : E3}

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


/-- Penalized selection from a putative hole, on the scale R = 1.
The sublevel used for minimization is finite even if X is unbounded. -/
lemma marked_minimum (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    {t : ℝ} (ht' : 0 < t) (absent : ¬ (kernel X 1 ∩ Metric.closedBall a (2*t+30)).Nonempty) :
    let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  ∃ x y, mark x y ∧ (∀ z ∈ X, dist z x ≤ 20 → z ∉ kernel X 1) ∧
    (∀ u v, mark u v → t*dist y x ≤ dist u x + t*dist v u) := by
  have clear (z : E3) (d : dist z a ≤ 2*t+30) : z ∉ kernel X 1 :=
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
  have free (z : E3) (_hz : z ∈ X) (d : dist z x ≤ 20) : z ∉ kernel X 1 :=
    clear z (by linarith only [dist_triangle z x a,hx,d])
  have sharp (u v : E3) (edge : mark u v) : t*dist y x ≤ dist u x+t*dist v u := by
    have h : J (x,y) ≤ J (u,v) := by
      rcases le_total (J (u,v)) (2*t+1) with h|h
      · exact minim (u,v) ⟨edge,h⟩
      exact p.trans h
    change dist x a+t*dist y x ≤ dist u a+t*dist v u at h
    linarith only [h,dist_triangle u x a]
  exact ⟨x,y,k,free,sharp⟩

end

section

/- Scaling is adapted from delone-set-crystalline-kernel-conjecture.R1
   (open-math-agents). We only need positivity and scaling, since we do
   not restrict the packing radius or require minimality after rescaling. -/
private lemma covering_radius_pos {X : Set E3} {r R : ℝ}
    (hpack : IsPackingRadius X r) (hcov : IsCoveringRadius X R) : 0 < R := by
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · obtain ⟨y, _, hy⟩ := hcov 0
    rw [Metric.mem_closedBall] at hy
    linarith [dist_nonneg (x := y) (y := 0)]
  · have hmem : ∀ a : E3, a ∈ X := fun a => by
      obtain ⟨y, hyX, hy⟩ := hcov a
      rw [Metric.mem_closedBall, dist_le_zero] at hy
      rwa [← hy]
    let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (r / 2)
    have hnorm : ‖e0‖ = r / 2 := by
      simp [e0]; exact hpack.1.le
    have h0 : (0 : E3) ∈ X ∩ Metric.ball 0 r := ⟨hmem 0, by simp [hpack.1]⟩
    have he : e0 ∈ X ∩ Metric.ball 0 r := ⟨hmem e0, by
      rw [Metric.mem_ball, dist_zero_right, hnorm]; linarith [hpack.1]⟩
    have heq : e0 = 0 := hpack.2 0 he h0
    have : r / 2 = 0 := by rw [← hnorm, heq, norm_zero]
    linarith [hpack.1]

private lemma scale_packing {X : Set E3} {r c : ℝ} (hc : 0 < c)
    (hpack : IsPackingRadius X r) :
    IsPackingRadius ((fun y => c • y) '' X) (c * r) := by
  refine ⟨mul_pos hc hpack.1, fun a => ?_⟩
  rintro _ ⟨⟨x, hxX, rfl⟩, hxball⟩ _ ⟨⟨y, hyX, rfl⟩, hyball⟩
  rw [Metric.mem_ball] at hxball hyball
  have hx' : x ∈ X ∩ Metric.ball (c⁻¹ • a) r := by
    refine ⟨hxX, ?_⟩
    rw [Metric.mem_ball]
    have : dist x (c⁻¹ • a) = c⁻¹ * dist (c • x) a := by
      rw [dist_eq_norm, dist_eq_norm, show c • x - a = c • (x - c⁻¹ • a) by
        rw [smul_sub, smul_inv_smul₀ hc.ne'], norm_smul, Real.norm_of_nonneg hc.le]
      field_simp
    rw [this]
    have := mul_lt_mul_of_pos_left hxball (inv_pos.mpr hc)
    rwa [inv_mul_cancel_left₀ hc.ne'] at this
  have hy' : y ∈ X ∩ Metric.ball (c⁻¹ • a) r := by
    refine ⟨hyX, ?_⟩
    rw [Metric.mem_ball]
    have : dist y (c⁻¹ • a) = c⁻¹ * dist (c • y) a := by
      rw [dist_eq_norm, dist_eq_norm, show c • y - a = c • (y - c⁻¹ • a) by
        rw [smul_sub, smul_inv_smul₀ hc.ne'], norm_smul, Real.norm_of_nonneg hc.le]
      field_simp
    rw [this]
    have := mul_lt_mul_of_pos_left hyball (inv_pos.mpr hc)
    rwa [inv_mul_cancel_left₀ hc.ne'] at this
  rw [hpack.2 (c⁻¹ • a) hx' hy']

private lemma scale_covering {X : Set E3} {R c : ℝ} (hc : 0 < c)
    (hcov : IsCoveringRadius X R) :
    IsCoveringRadius ((fun y => c • y) '' X) (c * R) := by
  intro a
  obtain ⟨x, hxX, hxb⟩ := hcov (c⁻¹ • a)
  rw [Metric.mem_closedBall] at hxb
  refine ⟨c • x, ⟨x, hxX, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall]
  have : dist (c • x) a = c * dist x (c⁻¹ • a) := by
    rw [dist_eq_norm, dist_eq_norm, show c • x - a = c • (x - c⁻¹ • a) by
      rw [smul_sub, smul_inv_smul₀ hc.ne'], norm_smul, Real.norm_of_nonneg hc.le]
  rw [this]
  exact mul_le_mul_of_nonneg_left hxb hc.le

private lemma scale_kernel {X : Set E3} {R c : ℝ} (hc : 0 < c) {x : E3}
    (hx : c • x ∈ kernel ((fun y => c • y) '' X) (c * R)) : x ∈ kernel X R := by
  have hxX : x ∈ X := by
    obtain ⟨y, hyX, hy⟩ := hx.1
    have : y = x := smul_right_injective E3 hc.ne' hy
    rwa [← this]
  refine ⟨hxX, fun A ⟨hdet, hstab⟩ => ?_⟩
  refine hx.2 A ⟨hdet, ?_⟩
  ext z
  constructor
  · rintro ⟨w, ⟨⟨u, huX, rfl⟩, hwball⟩, rfl⟩
    rw [Metric.mem_closedBall] at hwball
    have huball : u ∈ cluster X x (2 * R) := by
      refine ⟨huX, ?_⟩
      rw [Metric.mem_closedBall]
      have : dist (c • u) (c • x) = c * dist u x := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
      rw [this] at hwball
      nlinarith
    have hAu : about x A u ∈ cluster X x (2 * R) := by
      rw [← hstab]; exact ⟨u, huball, rfl⟩
    have heq : about (c • x) A (c • u) = c • about x A u := by
      unfold about
      rw [← smul_sub, map_smul, smul_add]
    rw [heq]
    refine ⟨⟨about x A u, hAu.1, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall]
    have : dist (c • about x A u) (c • x) = c * dist (about x A u) x := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
    rw [this]
    have := Metric.mem_closedBall.mp hAu.2
    nlinarith
  · rintro ⟨⟨v, hvX, rfl⟩, hvball⟩
    rw [Metric.mem_closedBall] at hvball
    have hvd : v ∈ cluster X x (2 * R) := by
      refine ⟨hvX, ?_⟩
      rw [Metric.mem_closedBall]
      have : dist (c • v) (c • x) = c * dist v x := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
      rw [this] at hvball
      nlinarith
    rw [← hstab] at hvd
    obtain ⟨u, hucl, rfl⟩ := hvd
    refine ⟨c • u, ⟨⟨u, hucl.1, rfl⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall]
      have : dist (c • u) (c • x) = c * dist u x := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
      rw [this]
      have := Metric.mem_closedBall.mp hucl.2
      nlinarith
    · unfold about
      dsimp only
      rw [← smul_sub, map_smul, smul_add]


lemma unscale {C : ℝ}
    (uniform : ∀ (Y : Set E3) (s : ℝ), IsPackingRadius Y s → IsCoveringRadius Y 1 →
      ∀ a : E3, (kernel Y 1 ∩ Metric.closedBall a C).Nonempty)
    (X : Set E3) (r R : ℝ) (hpack : IsPackingRadius X r) (hcov : IsCoveringRadius X R)
    (a : E3) : (kernel X R ∩ Metric.closedBall a (C * R)).Nonempty := by
  have hRpos : 0 < R := covering_radius_pos hpack hcov
  let Y : Set E3 := (fun y => R⁻¹ • y) '' X
  have hYpack : IsPackingRadius Y (r / R) := by
    have := scale_packing (inv_pos.mpr hRpos) hpack
    simpa [Y, div_eq_inv_mul] using this
  have hYcov : IsCoveringRadius Y 1 := by
    have := scale_covering (inv_pos.mpr hRpos) hcov
    simpa [Y, inv_mul_cancel₀ hRpos.ne'] using this
  obtain ⟨y, hyK, hyB⟩ := uniform Y (r / R) hYpack hYcov (R⁻¹ • a)
  have hxK : R • y ∈ kernel X R := by
    have := scale_kernel (X := X) (R := R) (inv_pos.mpr hRpos) (x := R • y)
    have h1eq : R⁻¹ • (R • y) = y := inv_smul_smul₀ hRpos.ne' y
    have h2eq : R⁻¹ * R = 1 := inv_mul_cancel₀ hRpos.ne'
    exact this (by simpa [Y, h1eq, h2eq] using hyK)
  refine ⟨R • y, hxK, ?_⟩
  rw [Metric.mem_closedBall]
  have hdist : dist (R • y) a = R * dist y (R⁻¹ • a) := by
    rw [dist_eq_norm, dist_eq_norm, show R • y - a = R • (y - R⁻¹ • a) by
      rw [smul_sub, smul_inv_smul₀ hRpos.ne'], norm_smul, Real.norm_of_nonneg hRpos.le]
  rw [hdist]
  exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hyB) hRpos.le |>.trans_eq (mul_comm _ _)

end

section

variable {X V : Set E3} {A : E3 ≃ₗᵢ[ℝ] E3} {x v w o : E3} {k p r : ℝ}

/-- An inner turn permutes the directions because it preserves adjacent
vertices and commutes with negation. -/
lemma rotates_vertices (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (pp : 0 < p) (bp : p ≤ 5/3)
    (rays : ∀ y ∈ X, dist y o ≤ p → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v)
    (shell : ∀ u ∈ V, o+p • u ∈ X) (hv : v ∈ V) (k0 : 447/1000 ≤ k)
    (h : A ∈ localRotations X 1 (o+p • v)) (axis : A v = v)
    (j : ℕ) (w : E3) (hw : w ∈ V) : (A^j) w ∈ V := by
  have near (u : E3) (hu : u ∈ V) (d : k ≤ ⟪v,u⟫) : (A^j) u ∈ V := by
    have du : dist u v ≤ 6/5 := by
      have m : dist u v ^ 2 = 2-2*⟪v,u⟫ := by
        rw [dist_comm,dist_eq_norm,norm_sub_sq_real,unitV _ hv,unitV _ hu]; ring
      nlinarith only [m,k0,d,sq_nonneg (dist u v-6/5)]
    have site := pull_move pp bp h j u (shell _ hu) du
    rw [map_sub,pow_point A axis j,add_sub_cancel] at site
    have n : ‖(A^j) u‖ = 1 := by rw [(A^j).norm_map,unitV _ hu]
    obtain ⟨y,hy,eq⟩ := expressed_on_ray unitV (in_unit_ball pp rays) site n.le
    rw [n,one_smul] at eq
    exact eq.symm ▸ hy
  have handle (u : E3) (hu : u ∈ V) (d : ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = k) : (A^j) u ∈ V := by
    rcases d with d|d
    · rw [parallel_unit (unitV _ hv) (unitV _ hu) d,pow_point A axis j]
      exact hv
    exact near _ hu d.ge
  rcases angles _ hv _ hw with m|m|m|m
  · exact handle _ hw (Or.inl m)
  · have t := neg _ (handle (-w) (neg _ hw) (Or.inl (by rw [inner_neg_right,m,neg_neg])))
    rwa [map_neg,neg_neg] at t
  · exact handle _ hw (Or.inr m)
  have t := neg _ (handle (-w) (neg _ hw) (Or.inr (by rw [inner_neg_right,m,neg_neg])))
  rwa [map_neg,neg_neg] at t

lemma inner_guards (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (k0 : 447/1000 ≤ k) (k1 : k ≤ 448/1000)
    (star : ∀ v ∈ V, ∀ q : E3, ⟪q,v⟫ < 794/1000 * ‖q‖ →
      ∃ w ∈ V, ⟪v,w⟫ = k ∧ ⟪q,v⟫ < ⟪q,w⟫)
    (adj : ∀ v ∈ V, ∃ w ∈ V, ⟪v,w⟫ = k)
    (pp : 0 < p) (bp : p ≤ 5/3)
    (rays : ∀ y ∈ X, dist y o ≤ p → ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v)
    (expand : ∀ b : ℝ, 0 < b → b ≤ 5/3 → (∃ v ∈ V, o+b • v ∈ X) →
      ∀ v ∈ V, o+b • v ∈ X)
    (shell : ∀ w ∈ V, o+p • w ∈ X) (ox : dist o x ≤ 2)
    (clear : ∀ y ∈ X, dist y x ≤ 20 → y ∉ kernel X 1) (v : E3) (hv : v ∈ V) :
    ∃ B ∈ localRotations X 1 (o+p • v), B v = v ∧ orderOf B = 5 ∧
      ∀ j : ℕ, ∀ w ∈ V, (B^j) w ∈ V := by
  have d : dist (o+p • v) o = p := by
    rw [dist_comm,dist_self_add_right,norm_smul,Real.norm_of_nonneg pp.le,unitV _ hv,mul_one]
  have no := clear _ (shell _ hv)
    (by linarith only [dist_triangle (o+p • v) o x,ox,bp,d])
  obtain ⟨B,h,bad⟩ : ∃ B ∈ localRotations X 1 (o+p • v),
      orderOf B ∉ ({1,2,3,4,6} : Set ℕ) := by
    by_contra! good
    exact no ⟨shell _ hv,good⟩
  have axis := lock_axis k0 k1 unitV angles star pp bp rays expand shell hv h bad
  obtain ⟨w,hw,vw⟩ := adj v hv
  exact ⟨B,h,axis,radial_turn_five fv count neg unitV pp bp rays shell hv hw vw k0 k1 h bad axis,
    rotates_vertices neg unitV angles pp bp rays shell hv k0 h axis⟩

end

section

variable {V F X : Set E3} {q : ℝ} {o x : E3}

lemma normalized_site (o : E3) (pq : 0 < q) (w : E3) : ∃ y : E3, w = o+q • y :=
  ⟨q⁻¹ • (w-o),by rw [smul_inv_smul₀ pq.ne',add_sub_cancel]⟩

lemma normalized_norm (o : E3) (pq : 0 < q) (w : E3) : dist (o+q • w) o = q*‖w‖ := by
  rw [dist_comm,dist_self_add_right,norm_smul,Real.norm_of_nonneg pq.le]

lemma normalized_off (o : E3) (pq : 0 < q) (w : E3) :
    (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ o+q • w = o+b • v) ↔
    (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ w = b • v) := by
  constructor
  · rintro ⟨v,hv,b,pb,e⟩
    have d : q • w = b • v := add_left_cancel e
    exact ⟨v,hv,q⁻¹*b,by positivity,by rw [mul_smul,← d,inv_smul_smul₀ pq.ne']⟩
  rintro ⟨v,hv,b,pb,rfl⟩
  exact ⟨v,hv,q*b,by positivity,by rw [mul_smul]⟩

lemma normalized_about (o z y : E3) (q : ℝ) (A : E3 ≃ₗᵢ[ℝ] E3) :
    about (o+q • z) A (o+q • y) = o+q • about z A y := by
  unfold about
  rw [add_sub_add_left_eq_sub,← smul_sub,map_smul,add_assoc,← smul_add]

lemma normalized_finite (pack : IsPackingRadius X q) (o : E3) {s : ℝ} (ps : 0 < s) (z : E3) :
    {y : E3 | o+s • y ∈ X ∧ ‖y‖ = ‖z‖}.Finite := by
  refine ((finite_part pack o (s*‖z‖)).image (fun w => s⁻¹ • (w-o))).subset ?_
  rintro y ⟨hy,e⟩
  refine ⟨o+s • y,⟨hy,Metric.mem_closedBall.mpr ?_⟩,?_⟩
  · rw [normalized_norm o ps,e]
  change s⁻¹ • ((o+s • y)-o) = y
  rw [add_sub_cancel_left,inv_smul_smul₀ ps.ne']

end

section

variable {X V F : Set E3} {q a p h k r : ℝ} {o x z : E3}

lemma radius_transport (pq : 0 < q) (h1 : q*h ≤ 1)
    (guards : ∀ v ∈ V, ∃ B ∈ localRotations X 1 (o+(q*p) • v), B v = v ∧ orderOf B = 5 ∧
      ∀ j : ℕ, ∀ w ∈ V, (B^j) w ∈ V) (z : E3) :
    let S := {y : E3 | o+q • y ∈ X ∧ ‖y‖ = ‖z‖}
    (∀ v ∈ V, ∃ B : E3 ≃ₗᵢ[ℝ] E3, LinearMap.det B.toLinearMap = 1 ∧
      B v = v ∧ orderOf B = 5 ∧
      (∀ j : ℕ, ∀ w ∈ V, (B^j) w ∈ V) ∧
      (∀ y ∈ S, dist y (p • v) ≤ 2*h → ∀ j : ℕ, (B^j) y ∈ S)) := by
  intro S v hv
  obtain ⟨B,hB,bv,ord,perm⟩ := guards v hv
  refine ⟨B,hB.1,bv,ord,perm,?_⟩
  rw [mul_smul] at hB
  intro y hy d j
  have l : dist (o+q • y) (o+q • p • v) ≤ 2 := by
    rw [dilated_dist _ _ _ pq]
    linarith only [mul_le_mul_of_nonneg_left d pq.le,h1]
  have m := (steps hB hy.1 l j).1
  rw [normalized_about] at m
  have e : about (p • v) (B^j) y = (B^j) y := by
    unfold about
    rw [map_sub,map_smul,pow_point B bv j,add_sub_cancel]
  rw [e] at m
  exact ⟨m,by rw [(B^j).norm_map,hy.2]⟩

/-- Select a noncentral tie whenever possible. This is needed only
for the boundary configuration where a central tie creates another tie. -/
lemma prefer_noncentral (X : Set E3) (P : E3 → Prop) (o : E3) (q h : ℝ)
    (tie : ∃ z ∈ X, ∃ u ∈ F, ¬ P z ∧ dist z (o+q • u) = h) :
    ∃ z ∈ X, ∃ u ∈ F, ¬ P z ∧ dist z (o+q • u) = h ∧
      (dist z o = q+h → ∀ y ∈ X, ¬ P y → ∀ f ∈ F, dist y (o+q • f) = h → dist y o = q+h) := by
  by_cases has : ∃ z ∈ X, ∃ u ∈ F, ¬ P z ∧ dist z (o+q • u) = h ∧ dist z o ≠ q+h
  · obtain ⟨z,hz,u,hu,off,hit,ne⟩ := has
    exact ⟨z,hz,u,hu,off,hit,fun e => (ne e).elim⟩
  obtain ⟨z,hz,u,hu,off,hit⟩ := tie
  exact ⟨z,hz,u,hu,off,hit,fun _ y hy dy f hf m => by
    by_contra ne; exact has ⟨y,hy,f,hf,dy,m,ne⟩⟩

lemma outer_turn (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (ox : dist o x ≤ 2) (clear : ∀ y ∈ X, dist y x ≤ 20 → y ∉ kernel X 1)
    (pq : 0 < q) (bq : q ≤ 5/3) (bh : h ≤ 1) (hz : z ∈ X)
    {u : E3} (nu : ‖u‖ = 1) (hit : dist z (o+q • u) = h) :
    ∃ A ∈ localRotations X 1 z, 0 < orderOf A ∧ orderOf A ∉ ({1,2,3,4,6} : Set ℕ) := by
  have e := normalized_norm o pq u
  rw [nu,mul_one] at e
  have b : dist z x ≤ 20 := by
    linarith only [ox,dist_triangle z o x,dist_triangle z (o+q • u) o,e,bq,bh,hit]
  obtain ⟨y,_,hy,d,A,g,bad,m⟩ := first_partner pack cover hz (clear _ hz b)
  exact ⟨A,g,finite_order pack g bad hy d m,bad⟩

end

section

variable {X V F : Set E3} {q a p h k r : ℝ} {o z : E3} {A : E3 ≃ₗᵢ[ℝ] E3}

set_option maxHeartbeats 600000 in
lemma finite_obstruction (obstruct : H4) (pack : IsPackingRadius X r)
    (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (pk : 0 < k) (sq : 5*k^2 = 1) (pa : 0 < a) (eq : 3*a^2 = 1+2*k)
    (defF : ∀ u, u ∈ F ↔ ∃ v ∈ V, ∃ w ∈ V, ∃ x ∈ V,
      ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧ u = (3*a)⁻¹ • (v+w+x))
    (pq : 0 < q) (pp : 0 < q*p) (ph : 0 ≤ q*h) (h1 : q*h ≤ 1) (short : q*h < q)
    (cost : (q*h)^2 = (q*p)^2 + q^2 - 2*q*(q*p)*a)
    (shell : ∀ v ∈ V, o+(q*p) • v ∈ X)
    (guards : ∀ v ∈ V, ∃ B ∈ localRotations X 1 (o+(q*p) • v), B v = v ∧ orderOf B = 5 ∧
      ∀ j : ℕ, ∀ w ∈ V, (B^j) w ∈ V)
    (empty : ∀ y ∈ X, ∀ u ∈ F, q*h ≤ dist y (o+q • u))
    (root : ∀ y ∈ X, ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v) →
      q*p < dist y o ∧ 2*a*q-q*p < dist y o)
    (hz : o+q • z ∈ X)
    (off : ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ o+q • z = o+b • v))
    (hit : ∃ u ∈ F, dist (o+q • z) (o+q • u) = q*h)
    (central : dist (o+q • z) o = q+q*h → ∀ y ∈ X, ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v) →
      ∀ u ∈ F, dist y (o+q • u) = q*h → dist y o = q+q*h)
    (hA : A ∈ localRotations X 1 (o+q • z)) (pos : 0 < orderOf A)
    (bad : orderOf A ∉ ({1,2,3,4,6} : Set ℕ)) : False := by
  let S := {y : E3 | o+q • y ∈ X ∧ ‖y‖ = ‖z‖}
  let line (y : E3) := ∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = b • v
  have p0 : 0 < p := pos_of_mul_pos_right pp pq.le
  have h0 : 0 ≤ h := nonneg_of_mul_nonneg_right ph pq
  have sh : h < 1 := (mul_lt_mul_iff_right₀ pq).mp (by rwa [mul_one])
  have co : h^2 = p^2+1-2*p*a := by
    apply mul_left_cancel₀ (pow_ne_zero 2 pq.ne')
    linear_combination cost
  have balls (y : E3) (hy : o+q • y ∈ X) (u : E3) (hu : u ∈ F) : h ≤ dist y u := by
    have m := empty _ hy _ hu
    rw [dilated_dist _ _ _ pq] at m
    exact (mul_le_mul_iff_right₀ pq).mp m
  have roots (y : E3) (hy : o+q • y ∈ X) (dy : ¬ line y) :
      p < ‖y‖ ∧ 2*a-p < ‖y‖ := by
    obtain ⟨l,s⟩ := root _ hy (fun e => dy ((normalized_off o pq y).mp e))
    rw [normalized_norm o pq] at l s
    exact ⟨(mul_lt_mul_iff_right₀ pq).mp l,
      (mul_lt_mul_iff_right₀ pq).mp (by linarith only [s])⟩
  have dz : ¬ line z := fun g => off ((normalized_off o pq z).mpr g)
  have step := obstruct V k a pk sq pa eq fv count neg unitV angles
  have Fsame : F = {u | ∃ v ∈ V, ∃ w ∈ V, ∃ x ∈ V,
      ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧ u = (3*a)⁻¹ • (v+w+x)} := Set.ext defF
  obtain ⟨u,hu,hit⟩ := hit
  rw [dilated_dist _ _ _ pq] at hit
  have tie : dist z u = h := mul_left_cancel₀ pq.ne' hit
  subst F
  refine step p h p0 h0 sh co z dz (roots z hz dz).1 (roots z hz dz).2
    (balls z hz) ⟨u,hu,tie⟩ S (normalized_finite pack o pq z) ⟨hz,rfl⟩
    (fun _ hy => hy.2) (radius_transport pq h1 guards z) A hA.1 pos bad ?_
  intro y m d j w
  have hy : o+q • y ∈ X := by
    rcases m with m|⟨v,hv,rfl⟩
    · exact m.1
    rw [← mul_smul]
    exact shell _ hv
  have db : dist (o+q • y) (o+q • z) ≤ 2 := by
    rw [dilated_dist _ _ _ pq]
    linarith only [mul_le_mul_of_nonneg_left d pq.le,h1]
  have hw : o+q • w ∈ X := by
    have c := (steps hA hy db j).1
    rw [normalized_about] at c
    exact c
  refine ⟨balls w hw,fun nw => ⟨(roots w hw nw).1,(roots w hw nw).2,?_⟩⟩
  intro cen f hf tied
  have ce : dist (o+q • z) o = q+q*h := by rw [normalized_norm o pq,cen]; ring
  have df : dist (o+q • w) (o+q • f) = q*h := by rw [dilated_dist _ _ _ pq,tied]
  have res := central ce _ hw (fun g => nw ((normalized_off o pq w).mp g)) f hf df
  rw [normalized_norm o pq] at res
  exact mul_left_cancel₀ pq.ne' (by linarith only [res])

end

section

variable {X V : Set E3} {s a k r : ℝ} {o x : E3}

lemma kappa_bounds (pk : 0 < k) (sq : 5*k^2 = 1) :
    447/1000 ≤ k ∧ k ≤ 448/1000 := by
  constructor
  · by_contra! h
    nlinarith only [sq,pow_lt_pow_left₀ h pk.le (by decide : (2:ℕ) ≠ 0)]
  by_contra! h
  nlinarith only [sq,pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)]

set_option maxHeartbeats 600000 in
theorem after_shell (obstruct : H4)
    (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (clear : ∀ y ∈ X, dist y x ≤ 20 → y ∉ kernel X 1)
    (fv : V.Finite) (count : V.ncard = 12) (neg : ∀ z ∈ V, -z ∈ V)
    (unitV : ∀ z ∈ V, ‖z‖ = 1)
    (angles : ∀ v ∈ V, ∀ u ∈ V, ⟪v,u⟫ = 1 ∨ ⟪v,u⟫ = -1 ∨ ⟪v,u⟫ = k ∨ ⟪v,u⟫ = -k)
    (pk : 0 < k) (sq : 5*k^2 = 1) (pa : 0 < a) (eq : 3*a^2 = 1+2*k)
    (ox : dist o x ≤ 2) (ps : 0 < s) (init : ∀ v ∈ V, o+s • v ∈ X)
    (gap : ∀ y ∈ X, ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v) → s < a*dist y o)
    (expand : ∀ b : ℝ, 0 < b → b ≤ 5/3 → (∃ v ∈ V, o+b • v ∈ X) →
      ∀ v ∈ V, o+b • v ∈ X) : False := by
  let F : Set E3 := {u | ∃ v ∈ V, ∃ w ∈ V, ∃ x ∈ V,
      ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧ u = (3*a)⁻¹ • (v+w+x)}
  let P (y : E3) := (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v)
  have df : ∀ u, u ∈ F ↔ ∃ v ∈ V, ∃ w ∈ V, ∃ x ∈ V,
      ⟪v,w⟫ = k ∧ ⟪v,x⟫ = k ∧ ⟪w,x⟫ = k ∧ u = (3*a)⁻¹ • (v+w+x) := fun _ => Iff.rfl
  obtain ⟨k0,k1⟩ := kappa_bounds pk sq
  have ca : a ≤ 4/5 := by
    by_contra! h
    nlinarith only [eq,k1,pow_lt_pow_left₀ h (by norm_num) (by decide : (2:ℕ) ≠ 0)]
  obtain ⟨star,adj,unitF,dual,touch,strong⟩ :=
    dual_geometry fv count neg unitV angles k0 k1 sq pa eq df o
  obtain ⟨v,hv⟩ := (Set.ncard_pos fv).mp (by omega)
  obtain ⟨p,q,h,pp,bp,pq,bq,ph,h1,short,cost,hp,empty,tie,root⟩ :=
    first_contact pack cover o P (fun _ h => h) unitV (normal_finite fv df) unitF pa ca
      dual touch strong ps ⟨v,hv,init v hv⟩ gap
  have shell := expand p pp bp hp
  have rays : ∀ y ∈ X, dist y o ≤ p → P y := by
    intro y hy d
    by_contra no
    exact d.not_gt (root _ hy no).1
  have guards := inner_guards fv count neg unitV angles k0 k1 star adj pp bp rays expand
    shell ox clear
  obtain ⟨z,hz,u,hu,off,hit,central⟩ := prefer_noncentral X P o q h tie
  obtain ⟨A,hA,pos,bad⟩ := outer_turn pack cover ox clear pq bq h1 hz (unitF _ hu) hit
  obtain ⟨p',rfl⟩ : ∃ b : ℝ, p = q*b := ⟨p/q,(mul_div_cancel₀ _ pq.ne').symm⟩
  obtain ⟨h',rfl⟩ : ∃ b : ℝ, h = q*b := ⟨h/q,(mul_div_cancel₀ _ pq.ne').symm⟩
  obtain ⟨z',rfl⟩ := normalized_site o pq z
  exact finite_obstruction obstruct pack fv count neg unitV angles pk sq pa eq df pq pp ph h1
    short cost shell guards empty root hz off ⟨u,hu,hit⟩ central hA pos bad

end

section

lemma normalized_result (two_way : H1) (rings : H2) (single : H3) (exterior : H4)
    (X : Set E3) (r : ℝ) (pack : IsPackingRadius X r) (cover : IsCoveringRadius X 1)
    (u : E3) : (kernel X 1 ∩ Metric.closedBall u (2*10^9+30)).Nonempty := by
  by_contra missing
  let t : ℝ := 10^9
  let mark (x y : E3) := x ∈ X ∧ y ∈ X ∧ dist y x ≤ 2 ∧
    ∃ A ∈ localRotations X 1 x, orderOf A ∉ ({1,2,3,4,6} : Set ℕ) ∧ A (y-x) ≠ y-x
  obtain ⟨x,y,xy,clear,sharp⟩ := marked_minimum pack cover (t := t) (by norm_num [t]) missing
  have seed : ∃ (o : E3) (V : Set E3) (s k a : ℝ),
      0 < k ∧ 5*k^2 = 1 ∧ 0 < a ∧ 3*a^2 = 1+2*k ∧
      V.Finite ∧ V.ncard = 12 ∧ (∀ v ∈ V, -v ∈ V) ∧ (∀ v ∈ V, ‖v‖ = 1) ∧
      (∀ v ∈ V, ∀ w ∈ V, ⟪v,w⟫ = 1 ∨ ⟪v,w⟫ = -1 ∨ ⟪v,w⟫ = k ∨ ⟪v,w⟫ = -k) ∧
      dist o x ≤ 2 ∧ 0 < s ∧ (∀ v ∈ V, o+s • v ∈ X) ∧
      (∀ y ∈ X, ¬ (∃ v ∈ V, ∃ b : ℝ, 0 ≤ b ∧ y = o+b • v) → s < a*dist y o) ∧
      (∀ b : ℝ, 0 < b → b ≤ 5/3 → (∃ v ∈ V, o+b • v ∈ X) → ∀ v ∈ V, o+b • v ∈ X) := by
    by_cases reverse : ∃ z, dist z x = dist y x ∧ mark x z ∧ mark z x
    · obtain ⟨z,d,m,n⟩ := reverse
      have sharp' (v w : E3) (g : mark v w) : t*dist z x ≤ dist v x + t*dist w v := by
        rw [d]
        exact sharp v w g
      exact rings X r pack cover x z m clear sharp' n (two_way X r pack cover x z m clear sharp' n)
    exact single X r pack cover x y xy clear sharp (fun z dz a b => reverse ⟨z,dz,a,b⟩)
  obtain ⟨o,V,s,k,a,pk,sq,pa,eq,fv,count,neg,unitV,angles,ox,ps,init,gap,expand⟩ := seed
  exact after_shell exterior pack cover clear fv count neg unitV angles pk sq pa eq ox ps init gap expand

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_delone_set_crystalline_kernel_conjecture.main := by
  intro two_way rings single exterior
  exact ⟨2*10^9+30,fun X r R pack cover _ a =>
    unscale (normalized_result two_way rings single exterior) X r R pack cover a⟩

end OMA.R_delone_set_crystalline_kernel_conjecture_R3

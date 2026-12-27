import Mathlib

/-!
# A finite sufficient condition for the magnetic energy of benzenoids

Graph definitions by @nlhoahiep. The source is the project statement at
https://github.com/lefttosolve2/open-math-agents/blob/880d0f3d0f9624e3912df2260b4f69a623347eae/statements/benzenoid-zero-flux-minimises-huckel-energy.lean
The open question is omitted. The theorem Rim.energy_of_packed proves
the phase comparison for any finite set of cells admitting the given
integer allocation. See the proof note for the limits of this method.
-/
namespace OMA.S_benzenoid_zero_flux_minimises_huckel_energy

open BigOperators

/-- Two cells of the hexagonal tiling share an edge. -/
def cellAdj (c d : ℤ × ℤ) : Prop :=
  d - c ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Set (ℤ × ℤ))

/-- The edge-sharing graph of the cells. -/
def cellGraph : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel cellAdj

/-- The three cells (hexagons) around a vertex of the tiling. -/
def cellsOf : ℤ × ℤ × Bool → Finset (ℤ × ℤ)
  | (a, b, true) => {(a, b), (a + 1, b), (a, b + 1)}
  | (a, b, false) => {(a + 1, b), (a, b + 1), (a + 1, b + 1)}

/-- The six corners of a cell. -/
def corners : ℤ × ℤ → Finset (ℤ × ℤ × Bool)
  | (a, b) => {(a, b, true), (a - 1, b, true), (a, b - 1, true),
      (a - 1, b - 1, false), (a - 1, b, false), (a, b - 1, false)}

/-- `H` is a benzenoid: nonempty, connected, and without holes. -/
def IsBenzenoid (H : Finset (ℤ × ℤ)) : Prop :=
  H.Nonempty ∧ (cellGraph.induce (H : Set (ℤ × ℤ))).Connected ∧
    (cellGraph.induce (H : Set (ℤ × ℤ))ᶜ).Connected

/-- The vertices of the benzenoid `H`. -/
def verts (H : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ × Bool) :=
  H.biUnion corners

/-- `u v` is an edge of the benzenoid `H`. -/
def IsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Prop :=
  u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2 ∧ ∃ c ∈ cellsOf u ∩ cellsOf v, c ∈ H

/-- The magnetic Hückel matrix `A_θ` of the benzenoid `H`. -/
noncomputable def hamiltonian (H : Finset (ℤ × ℤ)) (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) :
    Matrix (verts H) (verts H) ℂ := by
  classical exact
    fun u v => if IsEdge H u v then Complex.exp (Complex.I * θ u v) else 0

/-- `Tr|A|`, the sum of the absolute values of the eigenvalues. -/
noncomputable def traceAbs {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  (A.charpoly.roots.map fun z => ‖z‖).sum

end OMA.S_benzenoid_zero_flux_minimises_huckel_energy

-- Credit: @bigdog69-lab

/- Signed covers suffice for zero-flux optimality.
The combinatorial argument uses edge currents, conservation of support
size and a two-term bound on the unit circle. For the energy comparison
we adapt the spectral lemmas from the merged catacondensed proof H2.
See the source and credit below. -/

/-
A signed elementary coefficient is a sum over permutations. Record the
integer net number of times each directed edge is used. Its pairing with
an antisymmetric phase assignment gives twice the phase of the cover.
-/
namespace Rim
open Equiv Finset
variable {V : Type} [Fintype V] [DecidableEq V]

def current (σ : Perm V) (i j : V) : ℤ :=
  (if σ i = j then 1 else 0) - (if σ j = i then 1 else 0)

noncomputable def angle (θ : V → V → ℝ) (σ : Perm V) : ℝ :=
  ∑ i, θ (σ i) i

noncomputable def wave (θ : V → V → ℝ) (σ : Perm V) : ℂ :=
  Complex.exp ((angle θ σ : ℂ) * Complex.I)

omit [DecidableEq V] in
theorem wave_unit (θ : V → V → ℝ) (σ : Perm V) : ‖wave θ σ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem flow (θ : V → V → ℝ) (hs : ∀ u v, θ v u = -θ u v) (σ : Perm V) :
    (∑ i, ∑ j, (current σ i j : ℝ) * θ j i) = 2 * angle θ σ := by
  simp only [current, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
    sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib]
  rw [sum_comm (f := fun i j => if σ j = i then θ j i else 0)]
  simp only [sum_ite_eq, mem_univ, if_true]
  have h : (∑ j, θ j (σ j)) = - (∑ j, θ (σ j) j) := by
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun j _ => hs _ _
  rw [h]
  unfold angle
  ring

theorem wave_add (θ : V → V → ℝ) (hs : ∀ u v, θ v u = -θ u v)
    {σ τ ρ : Perm V}
    (h : ∀ i j : V, current σ i j = current τ i j + current ρ i j) :
    wave θ σ = wave θ τ * wave θ ρ := by
  have he := flow θ hs σ
  simp only [h, Int.cast_add, add_mul, sum_add_distrib, flow θ hs] at he
  have ha : angle θ σ = angle θ τ + angle θ ρ := by linarith
  simp only [wave, ha, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Twice the slack is the squared norm of x + conjugate y − 2. -/
theorem split_cost {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    1 - (x*y).re ≤ 2 * ((1-x.re) + (1-y.re)) := by
  have h1 := congrArg (· ^ 2) hx
  have h2 := congrArg (· ^ 2) hy
  rw [Complex.sq_norm, Complex.normSq_apply] at h1 h2
  rw [Complex.mul_re]
  nlinarith only [h1,h2,sq_nonneg (x.re + y.re - 2),sq_nonneg (x.im - y.im)]

def valid (R : V → V → Prop) (σ : Perm V) : Prop :=
  ∀ x, σ x ≠ x → R (σ x) x

def parity (σ : Perm V) : ℤ :=
  (Equiv.Perm.sign σ : ℤ) * (-1) ^ (σ.support.card / 2)

lemma parity_cases (σ : Perm V) : parity σ = 1 ∨ parity σ = -1 := by
  let u := Equiv.Perm.sign σ * (-1 : ℤˣ) ^ (σ.support.card / 2)
  have e : parity σ = (u : ℤ) := by
    simp [u, parity, Units.val_pow_eq_pow_val]
  rw [e]
  rcases Int.units_eq_one_or u with z|z <;> simp [z]

noncomputable def layer (R : V → V → Prop) (a : ℤ) : Finset (Perm V) := by
  classical exact univ.filter fun σ => valid R σ ∧ parity σ = a

@[simp] lemma mem_layer {R : V → V → Prop} {σ : Perm V} {a : ℤ} :
    σ ∈ layer R a ↔ valid R σ ∧ parity σ = a := by
  classical simp [layer]

end Rim

namespace Rim
open Equiv Finset
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Each copy of a negative term receives two pairs of positive terms.
The injection forbids using a positive copy twice. -/
def Packed (R : V → V → Prop) : Prop :=
  ∃ k : ℕ, 0 < k ∧
  ∃ f : (Perm V × Fin (2*k) × Bool) → (Perm V × Fin k),
    Set.InjOn f {p | valid R p.1 ∧ parity p.1 = -1} ∧
    (∀ σ, valid R σ → parity σ = -1 → ∀ i b,
      let τ := (f (σ,i,b)).1
      valid R τ ∧ parity τ = 1 ∧ τ.support.card = σ.support.card) ∧
    ∀ σ, valid R σ → parity σ = -1 → ∀ i x y,
      current σ x y = current (f (σ,i,true)).1 x y + current (f (σ,i,false)).1 x y

noncomputable def loss (θ : V → V → ℝ) (r : ℝ) (σ : Perm V) : ℝ :=
  r ^ σ.support.card * (1 - (wave θ σ).re)

theorem loss_nonneg (θ : V → V → ℝ) {r : ℝ} (hr : 0 ≤ r) (σ : Perm V) :
    0 ≤ loss θ r σ := by
  have h := Complex.re_le_norm (wave θ σ)
  rw [wave_unit] at h
  exact mul_nonneg (pow_nonneg hr _) (sub_nonneg.mpr h)

theorem loss_split (θ : V → V → ℝ) (hs : ∀ u v, θ v u = -θ u v)
    {r : ℝ} (hr : 0 ≤ r) {σ τ ρ : Perm V}
    (ht : τ.support.card = σ.support.card) (hu : ρ.support.card = σ.support.card)
    (h : ∀ i j : V, current σ i j = current τ i j + current ρ i j) :
    loss θ r σ ≤ 2 * (loss θ r τ + loss θ r ρ) := by
  unfold loss
  rw [wave_add θ hs h,ht,hu,←mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (split_cost (wave_unit _ _) (wave_unit _ _)) (pow_nonneg hr _)

/-- A sum over the image of an injection is at most the whole sum. -/
lemma injection_sum {α β : Type} (S : Finset α) (T : Finset β) (f : α → β)
    (hf : Set.InjOn f S) (ht : ∀ x ∈ S, f x ∈ T) (g : β → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑ x ∈ S, g (f x)) ≤ ∑ y ∈ T, g y := by
  classical
  rw [←sum_image hf]
  apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => hg a)
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact ht x hx

theorem budget {R : V → V → Prop} (hp : Packed R) (θ : V → V → ℝ)
    (hs : ∀ u v, θ v u = -θ u v) {r : ℝ} (hr : 0 ≤ r) :
    ∑ σ ∈ layer R (-1), loss θ r σ ≤ ∑ σ ∈ layer R 1, loss θ r σ := by
  classical
  obtain ⟨k,hk,f,inj,preserve,split⟩ := hp
  let S := layer R (-1) ×ˢ (univ : Finset (Fin (2*k) × Bool))
  let T := layer R 1 ×ˢ (univ : Finset (Fin k))
  have hinj : Set.InjOn f S := by
    apply inj.mono
    intro p h
    exact mem_layer.mp (mem_product.mp h).1
  have land (p) (h : p ∈ S) : f p ∈ T := by
    obtain ⟨a,b⟩ := mem_layer.mp (mem_product.mp h).1
    obtain ⟨u,v,_⟩ := preserve p.1 a b p.2.1 p.2.2
    exact mem_product.mpr ⟨mem_layer.mpr ⟨u,v⟩,mem_univ _⟩
  have charge := injection_sum S T f hinj land (fun p => loss θ r p.1)
    (fun _ => loss_nonneg _ hr _)
  dsimp only [S,T] at charge
  rw [sum_product,sum_product] at charge
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at charge
  let row (σ : Perm V) := ∑ i : Fin (2*k),
    (loss θ r (f (σ,i,true)).1 + loss θ r (f (σ,i,false)).1)
  have along (σ) (hσ : σ ∈ layer R (-1)) : (k : ℝ) * loss θ r σ ≤ row σ := by
    obtain ⟨v,s⟩ := mem_layer.mp hσ
    have hi (i : Fin (2*k)) (_ : i ∈ (univ : Finset (Fin (2*k)))) :
        loss θ r σ ≤ 2 * (loss θ r (f (σ,i,true)).1 + loss θ r (f (σ,i,false)).1) :=
      loss_split θ hs hr (preserve _ v s i true).2.2 (preserve _ v s i false).2.2 (split _ v s i)
    have a := sum_le_sum hi
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum,Nat.cast_mul,Nat.cast_ofNat] at a
    unfold row
    linarith
  have z := (sum_le_sum along).trans charge
  rw [←mul_sum,←mul_sum] at z
  exact le_of_mul_le_mul_left z (by exact_mod_cast hk : (0:ℝ) < k)

end Rim

namespace Rim
open Equiv Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def shift (A : Matrix V V ℂ) (r : ℝ) :=
  (1 : Matrix V V ℂ) + ((r : ℂ) * Complex.I) • A

noncomputable def term (A : Matrix V V ℂ) (r : ℝ) (σ : Perm V) :=
  (((Perm.sign σ : ℤ) : ℂ)) * ∏ i, shift A r (σ i) i

def Shape (R : V → V → Prop) (θ : V → V → ℝ) (A : Matrix V V ℂ) : Prop :=
  (∀ x, A x x = 0) ∧
  (∀ i j, i ≠ j → R i j → A i j = Complex.exp ((θ i j : ℂ) * Complex.I)) ∧
  ∀ i j, i ≠ j → ¬R i j → A i j = 0

variable {R : V → V → Prop} {θ : V → V → ℝ} {A : Matrix V V ℂ}

lemma off (ha : Shape R θ A) {r : ℝ} {σ : Perm V} (h : ¬valid R σ) :
    term A r σ = 0 := by
  unfold valid at h
  push Not at h
  obtain ⟨i,hi,hn⟩ := h
  have e : shift A r (σ i) i = 0 := by
    simp [shift, one_apply, hi, ha.2.2 _ _ hi hn]
  unfold term
  rw [prod_eq_zero (f := fun j => shift A r (σ j) j) (mem_univ i) e, mul_zero]

omit [Fintype V] [DecidableEq V] in
lemma fixed_zero (hs : ∀ u v, θ v u = -θ u v) (i : V) : θ i i = 0 := by
  linarith [hs i i]

omit [DecidableEq V] in
lemma unit_product (θ : V → V → ℝ) (σ : Perm V) :
    ∏ i, Complex.exp ((θ (σ i) i : ℂ) * Complex.I) = wave θ σ := by
  rw [←Complex.exp_sum, ←Finset.sum_mul, ←Complex.ofReal_sum]
  rfl

lemma term_on (ha : Shape R θ A) (hs : ∀ u v, θ v u = -θ u v)
    {σ : Perm V} (hv : valid R σ) (he : Even σ.support.card) (r : ℝ) :
    term A r σ =
      ((parity σ : ℂ) * (r:ℂ) ^ σ.support.card) * wave θ σ := by
  have entry (i : V) :
      shift A r (σ i) i = (if σ i = i then 1 else ((r : ℂ) * Complex.I)) *
        Complex.exp ((θ (σ i) i : ℂ) * Complex.I) := by
    by_cases h : σ i = i
    · simp [shift,h,ha.1,fixed_zero hs]
    · simp [shift, one_apply, h, ha.2.1 _ _ h (hv i h)]
  have raised : (∏ i, if σ i = i then (1:ℂ) else (r:ℂ)*Complex.I) =
      ((r:ℂ)*Complex.I)^σ.support.card := by
    have h := Finset.prod_filter (s := univ) (fun i => σ i ≠ i) (fun _ : V => (r:ℂ)*Complex.I)
    simp only [ite_not] at h
    rw [←h, prod_const]
    congr
  have sq : Complex.I ^ σ.support.card = (-1:ℂ) ^ (σ.support.card/2) := by
    obtain ⟨k,hk⟩ := he
    rw [hk,show (k+k)/2=k by omega, ←two_mul, pow_mul, Complex.I_sq]
  unfold term
  simp_rw [entry]
  rw [prod_mul_distrib, raised, unit_product, mul_pow, sq]
  unfold parity
  push_cast
  ring

open Classical
theorem det_expansion (ha : Shape R θ A) (hs : ∀ u v, θ v u = -θ u v)
    (he : ∀ σ, valid R σ → Even σ.support.card) (r : ℝ) :
    (shift A r).det =
    ∑ σ ∈ univ.filter (valid R), ((parity σ : ℂ) * (r:ℂ) ^ σ.support.card) * wave θ σ := by
  classical
  rw [Matrix.det_apply']
  change ∑ σ, term A r σ = _
  symm
  rw [sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hv : valid R σ
  · rw [if_pos hv, term_on ha hs hv (he σ hv)]
  · rw [if_neg hv, off ha hv]

end Rim

namespace Rim
open Equiv Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V]
variable {R : V → V → Prop} {θ : V → V → ℝ} {A B : Matrix V V ℂ}

theorem shift_real (ha : Shape R θ A) (hs : ∀ u v, θ v u = -θ u v)
    (he : ∀ σ, valid R σ → Even σ.support.card) (hA : A.IsHermitian) (r : ℝ) :
    (((shift A r).det.re : ℝ) : ℂ) = (shift A r).det := by
  classical
  have flip : (shift A r)ᴴ = shift A (-r) := by
    unfold shift
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, hA.eq]
    simp
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def, ← det_conjTranspose, flip,
    det_expansion ha hs he, det_expansion ha hs he]
  apply sum_congr rfl
  intro σ hv
  rw [Complex.ofReal_neg, (he σ (mem_filter.mp hv).2).neg_pow]

omit [DecidableEq V] in
lemma wave_zero (σ : Perm V) : wave (fun _ _ => 0) σ = 1 := by
  simp [wave,angle]

theorem det_gap (ha : Shape R θ A) (hb : Shape R (fun _ _ => 0) B)
    (hs : ∀ u v, θ v u = -θ u v)
    (he : ∀ σ, valid R σ → Even σ.support.card) (r : ℝ) :
    (shift B r).det.re - (shift A r).det.re =
      (∑ σ ∈ layer R 1, loss θ r σ) - ∑ σ ∈ layer R (-1), loss θ r σ := by
  classical
  rw [det_expansion hb (by simp) he, det_expansion ha hs he,
    Complex.re_sum, Complex.re_sum, ←sum_sub_distrib]
  unfold layer
  simp only [sum_filter, ←sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  by_cases hv : valid R σ
  · rw [if_pos hv, wave_zero, mul_one]
    have hcast : ((r:ℂ) ^ σ.support.card) = ((r ^ σ.support.card : ℝ) : ℂ) := by simp
    rw [hcast]
    rcases parity_cases σ with h|h <;>
      simp [hv,h,loss,Complex.mul_re, -Complex.ofReal_pow] <;> ring
  · simp [hv]

theorem real_comparison (ha : Shape R θ A) (hb : Shape R (fun _ _ => 0) B)
    (hs : ∀ u v, θ v u = -θ u v)
    (he : ∀ σ, valid R σ → Even σ.support.card) (hp : Packed R)
    {r : ℝ} (hr : 0 ≤ r) :
    (shift A r).det.re ≤ (shift B r).det.re := by
  apply sub_nonneg.mp
  rw [det_gap ha hb hs he]
  exact sub_nonneg.mpr (budget hp θ hs hr)

end Rim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/880d0f3d0f9624e3912df2260b4f69a623347eae/proofs/benzenoid-zero-flux-minimises-huckel-energy.R1.H2.lean (via LTS Wiki)
-- Adapted from @damred, PR 376040. Finite Coulson integral and spectral comparison.
-- The original H2 credits for the two edge lemmas are retained below.
namespace Peri
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators
section

open Real Filter Set
open scoped Topology BigOperators
namespace FluxCoulson
noncomputable def primitive (a t : ℝ) : ℝ :=
  t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a)

lemma primitive_zero : primitive 0 = fun _ => 0 := by
  funext t
  simp [primitive]

lemma deriv_primitive (a t : ℝ) (ht : 0 < t) (ha : 0 ≤ a) :
    HasDerivAt (primitive a) (Real.log (1 + (a/t)^2)) t := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simpa using (hasDerivAt_const t (0 : ℝ))
  have ha0 : a ≠ 0 := h
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hpos : 0 < 1+(a/t)^2 := by positivity
  have hdiv := (hasDerivAt_const t a).div (hasDerivAt_id t) ht0
  have hlog := ((hasDerivAt_const t (1:ℝ)).add (hdiv.pow 2)).log (ne_of_gt hpos)
  have har := (Real.hasDerivAt_arctan (t/a)).comp t ((hasDerivAt_id t).div_const a)
  have hf := ((hasDerivAt_id t).mul hlog).add (har.const_mul (2*a))
  convert hf using 1 <;> try rfl

  all_goals
    change Real.log (1+(a/t)^2) =
      1*Real.log (1+(a/t)^2) + t*((0+2*(a/t)^(2-1)*((0*t-a*1)/t^2))/(1+(a/t)^2))+
        2*a*(1/(1+(t/a)^2)*(1/a))
    norm_num
    field_simp [ha0, ht0, ne_of_gt hpos,
      show 1+(t/a)^2 ≠ 0 by positivity]
    ring

lemma tendsto_primitive_top (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) atTop (𝓝 (Real.pi*a)) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
  have h1 : Tendsto (fun t : ℝ => t * (a/t)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => a^2*t⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (a^2)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp [ne_of_gt hx]
  have hlog := Real.tendsto_mul_log_one_add_of_tendsto h1
  have hdiv : Tendsto (fun t : ℝ => t/a) atTop atTop :=
    tendsto_id.atTop_div_const hp
  have har := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hdiv
  have hh := hlog.add (har.const_mul (2*a))
  change Tendsto (fun t => t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a))
      atTop (𝓝 (π*a))
  simpa only [Function.comp_apply, show (0:ℝ)+2*a*(π/2)=π*a by ring] using hh

lemma tendsto_primitive_zero (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpoly : Tendsto (fun t : ℝ => t^2+a^2) (𝓝[>] 0) (𝓝 (0^2+a^2)) :=
    (ht.pow 2).add tendsto_const_nhds
  have hlog := hpoly.log (by simpa using pow_ne_zero 2 h)
  have hfirst := ht.mul hlog
  have hsecond : Tendsto (fun t : ℝ => 2 * t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have hh := tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
    simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc] using hh.const_mul 2
  have hthird := ((Real.continuous_arctan.tendsto (0/a)).comp (ht.div_const a)).const_mul (2*a)
  have hf := (hfirst.sub hsecond).add hthird
  have hf0 : Tendsto (fun t : ℝ => t * Real.log (t^2+a^2)-2*t*Real.log t+2*a*Real.arctan (t/a))
      (𝓝[>] 0) (𝓝 0) := by simpa [Function.comp_def] using hf
  refine hf0.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht0
  have ht1 : 0 < t := ht0
  have hn : t ≠ 0 := ne_of_gt ht1
  unfold primitive
  rw [show 1+(a/t)^2=(t^2+a^2)/(t^2) by field_simp [hn],
      Real.log_div (by positivity) (pow_ne_zero 2 hn), Real.log_pow]
  ring

theorem spectral_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hprod : ∀ t : ℝ, 0 < t →
      (∏ i, (1+(a i/t)^2)) ≤ ∏ i, (1+(b i/t)^2)) :
    (∑ i, a i) ≤ ∑ i, b i := by
  classical
  let G (t : ℝ) := (∑ i, primitive (b i) t) - ∑ i, primitive (a i) t
  let D (t : ℝ) := (∑ i, Real.log (1+(b i/t)^2)) - ∑ i, Real.log (1+(a i/t)^2)
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt G (D t) t := by
    exact (HasDerivAt.fun_sum fun i _ => deriv_primitive (b i) t ht (hb i)).sub
      (HasDerivAt.fun_sum fun i _ => deriv_primitive (a i) t ht (ha i))
  have hd (t : ℝ) (ht : 0 < t) : 0 ≤ D t := by
    have H := Real.log_le_log (show 0 < ∏ i, (1+(a i/t)^2) by positivity) (hprod t ht)
    rw [Real.log_prod (fun i _ => by positivity), Real.log_prod (fun i _ => by positivity)] at H
    exact sub_nonneg.mpr H
  have hm : MonotoneOn G (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun t ht => (hg t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(hg t ht).deriv]
      exact hd t ht
  have hzero : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => tendsto_primitive_zero (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_zero (a i) (ha i))
    simpa [G] using h1.sub h2
  have htop : Tendsto G atTop (𝓝 (π*((∑ i, b i)-∑ i, a i))) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => tendsto_primitive_top (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_top (a i) (ha i))
    simpa [G, Finset.mul_sum, mul_sub] using h1.sub h2
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ G t := by
    apply le_of_tendsto hzero
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with x hx hxt
    exact hm hx ht (le_of_lt hxt)
  have H := ge_of_tendsto htop ((eventually_gt_atTop (0:ℝ)).mono fun x hx => hn x hx)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left Real.pi_pos).mp H)

end FluxCoulson

end
section

open Matrix Polynomial Complex Finset
open scoped BigOperators
namespace FluxSpectrum
noncomputable def scaled {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ := 1 + (Complex.I / (t:ℂ)) • A

lemma scaled_charmatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ)
    (ht : 0 < t) :
    scaled A t = (-Complex.I/(t:ℂ)) • (Matrix.scalar ι (Complex.I*(t:ℂ)) - A) := by
  ext i j
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  by_cases h : i=j
  · subst j
    simp [scaled, Matrix.scalar_apply]
    field_simp [ht0]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [scaled, Matrix.scalar_apply, h]
    ring

lemma root_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) :
    (A.charpoly.roots.map (fun z => ‖z‖)).sum = ∑ i, |hA.eigenvalues i| := by
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, Complex.norm_real]

lemma determinant_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (t : ℝ) (ht : 0 < t) :
    ‖(scaled A t).det‖^2 = ∏ i, (1+(|hA.eigenvalues i|/t)^2) := by
  have Hnorm : ‖(scaled A t).det‖ =
      (1/t)^Fintype.card ι * ∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖ := by
    rw [scaled_charmatrix A t ht, Matrix.det_smul, ← Matrix.eval_charpoly,
      hA.charpoly_eq, Polynomial.eval_prod, norm_mul, norm_pow]
    simp [norm_prod,Real.norm_eq_abs,abs_of_pos ht]
  have h (x : ℝ) : ‖Complex.I*(t:ℂ)-(x:ℂ)‖^2 = t^2+x^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have Hprod : (∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖)^2 =
      ∏ i, (t^2+(hA.eigenvalues i)^2) := by
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i hi
    exact h _
  rw [Hnorm,mul_pow,Hprod,←pow_mul]
  rw [show (1/t)^(Fintype.card ι*2)=(∏ _ : ι, (1/t)^2) by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm],
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [div_pow, one_pow, sq_abs]
  field_simp [ne_of_gt ht]

end FluxSpectrum

end

section
namespace FluxEnergy
open Matrix Complex
open scoped BigOperators
-- The following two elementary bridge lemmas are credited to @SirMacke's
-- public alternate exact blob 9f2144375643d86255edad183cdf8e949fa5cad4.
lemma isEdge_symm {H : Finset (ℤ × ℤ)} {u v : ℤ × ℤ × Bool} (h : IsEdge H u v) :
    IsEdge H v u := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1.symm, by rwa [Finset.inter_comm], by rwa [Finset.inter_comm]⟩

lemma hamiltonian_isHermitian (H : Finset (ℤ × ℤ)) (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hθ : ∀ u v, θ v u = -θ u v) : (hamiltonian H θ).IsHermitian := by
  classical
  refine Matrix.IsHermitian.ext fun u v => ?_
  unfold hamiltonian
  by_cases h : IsEdge H u v
  · have h' := isEdge_symm h
    simp only [h, h', if_true]
    rw [Complex.star_def, ← Complex.exp_conj, hθ u v]
    simp
  · have h' : ¬ IsEdge H v u := fun k => h (isEdge_symm k)
    simp only [h, h', if_false, star_zero]
theorem energy_of_det (H : Finset (ℤ×ℤ)) (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ)
    (hs : ∀ u v, θ v u = -θ u v)
    (hdet : ∀ t : ℝ, 0<t →
      ‖(FluxSpectrum.scaled (hamiltonian H θ) t).det‖ ≤
      ‖(FluxSpectrum.scaled (hamiltonian H fun _ _=>0) t).det‖) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H fun _ _=>0) := by
  classical
  have ha := hamiltonian_isHermitian H θ hs
  have hb := hamiltonian_isHermitian H (fun _ _=>0) (by simp)
  unfold traceAbs
  rw [FluxSpectrum.root_mass _ ha,FluxSpectrum.root_mass _ hb]
  apply FluxCoulson.spectral_sum_le _ _ (fun i=>abs_nonneg _) (fun i=>abs_nonneg _)
  intro t ht
  rw [←FluxSpectrum.determinant_norm_sq _ ha t ht, ←FluxSpectrum.determinant_norm_sq _ hb t ht]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdet t ht) 2

end FluxEnergy
end
end Peri

namespace Rim
open Equiv Finset Matrix Peri
variable {V : Type} [Fintype V] [DecidableEq V]
variable {R : V → V → Prop} {θ : V → V → ℝ} {A B : Matrix V V ℂ}

omit [Fintype V] in
lemma reciprocal_shift (A : Matrix V V ℂ) (t : ℝ) :
    shift A t⁻¹ = FluxSpectrum.scaled A t := by
  simp only [shift, FluxSpectrum.scaled, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

lemma shift_ne_zero (hA : A.IsHermitian) {r : ℝ} (hr : 0 ≤ r) :
    (shift A r).det ≠ 0 := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simp [shift]
  have hp : 0 < r⁻¹ := inv_pos.mpr h
  have he := FluxSpectrum.determinant_norm_sq A hA _ hp
  rw [← reciprocal_shift, inv_inv] at he
  have hv : 0 < ‖(shift A r).det‖^2 := by
    rw [he]
    exact prod_pos fun _ _ => by positivity
  intro hz
  simp [hz] at hv

lemma continuous_shift (A : Matrix V V ℂ) :
    Continuous fun r : ℝ => (shift A r).det.re := by
  unfold shift
  fun_prop

/-- The determinant is real, continuous, nonzero and one at the origin. -/
lemma shift_norm (ha : Shape R θ A) (hs : ∀ u v, θ v u = -θ u v)
    (he : ∀ σ, valid R σ → Even σ.support.card) (hA : A.IsHermitian)
    {r : ℝ} (hr : 0 ≤ r) : ‖(shift A r).det‖ = (shift A r).det.re := by
  have hpos : 0 ≤ (shift A r).det.re := by
    by_contra! h
    have h0 : 0 ∈ Set.Icc (-(shift A 0).det.re) (-(shift A r).det.re) :=
      ⟨by simp [shift], by linarith⟩
    obtain ⟨s,hmem,hs0⟩ :=
      intermediate_value_Icc hr ((continuous_shift A).neg.continuousOn) h0
    have hh : (shift A s).det.re = 0 := neg_eq_zero.mp hs0
    have heq := shift_real ha hs he hA s
    rw [hh, Complex.ofReal_zero] at heq
    exact shift_ne_zero hA hmem.1 heq.symm
  conv_lhs => rw [← shift_real ha hs he hA r]
  exact Complex.norm_of_nonneg hpos

theorem compare (ha : Shape R θ A) (hb : Shape R (fun _ _ => 0) B)
    (hs : ∀ u v, θ v u = -θ u v)
    (he : ∀ σ, valid R σ → Even σ.support.card) (hp : Packed R)
    (hA : A.IsHermitian) (t : ℝ) (ht : 0 < t) :
    ‖(FluxSpectrum.scaled A t).det‖ ≤ ‖(FluxSpectrum.scaled B t).det‖ := by
  have hr : 0 ≤ t⁻¹ := le_of_lt (inv_pos.mpr ht)
  rw [← reciprocal_shift, ← reciprocal_shift, shift_norm ha hs he hA hr]
  exact (real_comparison ha hb hs he hp hr).trans (Complex.re_le_norm _)
end Rim

namespace Rim
open Equiv Finset
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

def bonded (H : Finset (ℤ × ℤ)) (x y : verts H) := IsEdge H x.val y.val

set_option maxHeartbeats 1600000 in
lemma two_color {H : Finset (ℤ × ℤ)} {u v : ℤ × ℤ × Bool} (h : IsEdge H u v) :
    u.2.2 ≠ v.2.2 := by
  obtain ⟨hne,hc,_⟩ := h
  obtain ⟨⟨a,b⟩,hp,⟨c,d⟩,hq,he⟩ := one_lt_card.mp (show 1 < (cellsOf u ∩ cellsOf v).card by omega)
  rcases u with ⟨x,y,_|_⟩ <;> rcases v with ⟨z,w,_|_⟩ <;>
    simp [cellsOf, Prod.ext_iff] at hp hq he hne ⊢ <;> omega

theorem covers_even {V : Type} [Fintype V] [DecidableEq V] (color : V → Bool) (σ : Perm V)
    (h : ∀ x, σ x ≠ x → color (σ x) ≠ color x) : Even σ.support.card := by
  let w := fun i => (color i).toNat
  have eq (x) : w (σ x) + w x = (if σ x = x then 0 else 1) +
      (if σ x = x then w x else 0) + (if σ x = x then w x else 0) := by
    by_cases hx : σ x = x
    · simp [hx]
    · simp only [if_neg hx, add_zero, w]
      have hn := h x hx
      cases e : color (σ x) <;> cases f : color x <;> simp_all
  have hsum := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun x _ => eq x)
  have moved : (∑ x, if σ x = x then 0 else 1 : ℕ) = σ.support.card := by
    rw [show (fun x => if σ x = x then (0:ℕ) else 1) =
        (fun x => if σ x ≠ x then (1:ℕ) else 0) by funext x; simp [ite_not]]
    rw [sum_boole]
    rfl
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, Equiv.sum_comp σ w, moved] at hsum
  exact ⟨(∑ x, w x) - (∑ x, if σ x = x then w x else 0),by omega⟩

lemma hex_even (H : Finset (ℤ × ℤ)) (σ : Perm (verts H)) (h : valid (bonded H) σ) :
    Even σ.support.card :=
  covers_even (fun v : verts H => v.val.2.2) σ (fun x e => two_color (h x e))

theorem actual (H : Finset (ℤ × ℤ)) (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) :
    Shape (bonded H) (fun i j => θ i.val j.val) (hamiltonian H θ) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro x
    have h : ¬ IsEdge H x.val x.val := fun j => j.1 rfl
    simp [hamiltonian,h]
  · intro x y _ h
    unfold bonded at h
    simp [hamiltonian,h,mul_comm]
  · intro x y _ h
    unfold bonded at h
    simp [hamiltonian,h]

end Rim

namespace Rim
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

theorem energy_of_packed (H : Finset (ℤ × ℤ)) (hp : Packed (bonded H))
    (θ : ℤ × ℤ × Bool → ℤ × ℤ × Bool → ℝ) (hs : ∀ u v, θ v u = -θ u v) :
    traceAbs (hamiltonian H θ) ≤ traceAbs (hamiltonian H (fun _ _ => 0)) := by
  apply Peri.FluxEnergy.energy_of_det H θ hs
  exact Rim.compare (actual H θ) (actual H (fun _ _ => 0))
    (fun u v => hs _ _) (hex_even H) hp (Peri.FluxEnergy.hamiltonian_isHermitian H θ hs)

end Rim

#print axioms Rim.budget
#print axioms Rim.real_comparison
#print axioms Rim.energy_of_packed

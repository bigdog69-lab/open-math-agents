import Chains

-- Credit: @bigdog69-lab with OpenAI Codex (GPT-6), 27 December 2026
-- Source: https://lefttosolve.com/chemistry/p/fixed-angle-chain-flat-state-connected
-- Part of the companion Lean proof. See README.md for verification instructions.

/-! Signed areas, segment separation, and incidences in the horizontal plane. -/

/- PlaneArea -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace

noncomputable section
namespace Plane

/-- Signed double area in the horizontal plane. -/
def ar (a b c : E3) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

def pos (a b c : E3) : Prop := 0 < ar a b c

def via (a b c : E3) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ b = (1-t) • a + t • c

def meet (a b c d : E3) : Prop :=
  ∃ x, x ∈ segment ℝ a b ∧ x ∈ segment ℝ c d

def sky (a : E3) : Prop := a 2 = 0

variable {a b c d e f g h z : E3} {r s t u : ℝ}


theorem spin (a b c : E3) : ar a b c = ar b c a := by unfold ar; ring
theorem back (a b c : E3) : ar a b c = -ar a c b := by unfold ar; ring
theorem refl (a b : E3) : ar a b b = 0 := by unfold ar; ring
theorem rep (a b : E3) : ar a b a = 0 := by unfold ar; ring

lemma cyc (h : pos a b c) : pos b c a := by
  unfold pos at *
  rwa [spin] at h
lemma rev (h : pos a b c) : ¬ pos a c b := by
  unfold pos at *
  rw [back a] at h
  linarith

theorem affine (a b c d : E3) : ar b c d + ar a d c + ar a b d + ar a c b = 0 := by
  unfold ar; ring
theorem plucker (z a b c d : E3) :
    ar z a b * ar z c d + ar z a c * ar z d b + ar z a d * ar z b c = 0 := by
  unfold ar; ring

lemma orient (h : ar a b c ≠ 0) (p : ¬ pos a b c) (q : ¬ pos a c b) : False := by
  unfold pos at *
  rw [back a c b] at q
  exact h (by linarith)

lemma ar_scale (a b c d : E3) (t : ℝ) :
    ar a b ((1-t) • c + t • d) = (1-t)*ar a b c + t*ar a b d := by
  simp only [ar,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem via.zero (p : via a b c) : ar a b c = 0 := by
  obtain ⟨t,_,_,rfl⟩ := p
  rw [spin,spin,ar_scale,refl,rep]
  ring

lemma via.first (p : via a b c) (x : E3) : pos a b x ↔ pos a c x := by
  obtain ⟨t,ht,_,rfl⟩ := p
  unfold pos
  rw [spin,spin,ar_scale,refl,mul_zero,zero_add,spin a c x,spin c x a]
  exact mul_pos_iff_of_pos_left ht

lemma via.last (p : via a b c) (x : E3) : pos b c x ↔ pos a c x := by
  obtain ⟨t,_,ht,rfl⟩ := p
  unfold pos
  rw [spin,ar_scale,rep,mul_zero,add_zero,spin a c x]
  exact mul_pos_iff_of_pos_left (sub_pos.mpr ht)

lemma via.flip (p : via a b c) : via c b a := by
  obtain ⟨t,ht,tp,rfl⟩ := p
  refine ⟨1-t,by linarith,by linarith,?_⟩
  rw [sub_sub_cancel,add_comm]

end Plane

end
end ChainLift

/- PlaneFacts -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace
noncomputable section

namespace Plane

variable {a b c d e f g h z : E3} {r s t u : ℝ}


def reverses (R : E3 → E3) : Prop :=
  ∀ a b c : E3, ar (R a) (R b) (R c) = -ar a b c

lemma reflect_pos {R : E3 → E3} (M : reverses R) (x : R a = d) (y : R b = e)
    (z : R c = f) (p : pos a b c) : pos f e d := by
  subst d e f
  unfold pos at *
  rw [M,spin,spin,back a]
  simpa using p

lemma cy2 (p : pos a b c) : pos c a b := cyc (cyc p)
lemma ncy (p : ¬pos a b c) : ¬pos b c a := fun q => p (cy2 q)
lemma ncy2 (p : ¬pos a b c) : ¬pos c a b := fun q => p (cyc q)
lemma via.minus (p : via a b c) : ¬ pos a b c := (not_lt_of_ge p.zero.le)
lemma via.minus' (p : via a b c) : ¬ pos a c b := ncy2 p.flip.minus
lemma ap (p : pos a b c) : 0 < ar a b c := p
lemma an (p : pos a c b) : ar a b c < 0 := by rw [back]; exact neg_neg_of_pos p
lemma ag (p : ¬pos a c b) : 0 ≤ ar a b c := by rw [back];exact neg_nonneg.mpr (not_lt.mp p)
lemma al (p : ¬pos a b c) : ar a b c ≤ 0 := not_lt.mp p
lemma p3 (z : r+s+t=0) (a : 0 < r) (b : 0 ≤ s) (c : 0 ≤ t) : False := by linarith
lemma n3 (z : r+s+t=0) (a : r < 0) (b : s ≤ 0) (c : t ≤ 0) : False := by linarith
lemma c3 (z : r+s+t=0) : s+t+r=0 := by linarith
lemma p4 (z : r+s+t+u=0) (a : 0 < r) (b : 0 ≤ s) (c : 0 ≤ t) (d : 0 ≤ u) : False := by linarith
lemma n4 (z : r+s+t+u=0) (a : r < 0) (b : s ≤ 0) (c : t ≤ 0) (d : u ≤ 0) : False := by linarith
lemma c4 (z : r+s+t+u=0) : s+t+u+r=0 := by linarith

lemma pp (a : 0 < r) (b : 0 < s) : 0 < r*s := mul_pos a b
lemma pn (a : 0 < r) (b : s < 0) : r*s < 0 := mul_neg_of_pos_of_neg a b
lemma np (a : r < 0) (b : 0 < s) : r*s < 0 := mul_neg_of_neg_of_pos a b
lemma nn (a : r < 0) (b : s < 0) : 0 < r*s := mul_pos_of_neg_of_neg a b
lemma gg (a : 0 ≤ r) (b : 0 ≤ s) : 0 ≤ r*s := mul_nonneg a b
lemma gl (a : 0 ≤ r) (b : s ≤ 0) : r*s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos a b
lemma lg (a : r ≤ 0) (b : 0 ≤ s) : r*s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg a b
lemma ll (a : r ≤ 0) (b : s ≤ 0) : 0 ≤ r*s := mul_nonneg_of_nonpos_of_nonpos a b

def wall (a b c d : E3) := pos a b c ∧ pos a b d
def block (z a b c d : E3) := pos z a c ∧ pos z a d ∧ pos z b c ∧ pos z b d

def apart (x y u a b c d : E3) :=
  wall a b c d ∨ wall b a c d ∨ wall c d a b ∨ wall d c a b ∨
  block x a b c d ∨ block x c d a b ∨ block y a b c d ∨ block y c d a b ∨
  block u a b c d ∨ block u c d a b

lemma wall.i (p : wall a b c d) : pos a b c := p.1
lemma wall.j (p : wall a b c d) : pos a b d := p.2
lemma block.i (p : block z a b c d) : pos z a c := p.1
lemma block.j (p : block z a b c d) : pos z a d := p.2.1
lemma block.k (p : block z a b c d) : pos z b c := p.2.2.1
lemma block.l (p : block z a b c d) : pos z b d := p.2.2.2
lemma noA (p : block a a b c d) : False := via_not p.i
  where via_not (q : pos a a c) : False := by unfold pos at q;rw [spin,rep] at q;exact lt_irrefl _ q
lemma noB (p : block b a b c d) : False := by
  have q := p.k; unfold pos at q;rw [spin,rep] at q;exact lt_irrefl _ q
lemma noC (p : block c a b c d) : False := by
  have q := p.i; unfold pos at q;rw [rep] at q;exact lt_irrefl _ q
lemma noD (p : block d a b c d) : False := by
  have q := p.j; unfold pos at q;rw [rep] at q;exact lt_irrefl _ q

lemma on_wall (p : pos a b c) (q : pos a b d)
    (w : z ∈ segment ℝ c d) : pos a b z := by
  rw [segment_eq_image] at w
  obtain ⟨t,ht,rfl⟩ := w
  unfold pos at *
  rw [ar_scale]
  rcases ht.1.eq_or_lt with h|h
  · subst t;simpa using p
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) p.le) (mul_pos h q)

lemma meet.symm (p : meet a b c d) : meet c d a b := by
  obtain ⟨x,r,s⟩ := p;exact ⟨x,s,r⟩

lemma meet.flip (p : meet a b c d) : meet b a c d := by
  unfold meet at *
  rwa [segment_symm]

lemma meet.ban (p : meet a b c d) (i : pos a b c) (j : pos a b d) : False := by
  obtain ⟨x,r,s⟩ := p
  have n := on_wall i j s
  rw [segment_eq_image] at r
  obtain ⟨t,_,rfl⟩ := r
  unfold pos at n
  rw [ar_scale,rep,refl] at n
  simp at n

lemma meet.ban' (p : meet a b c d) (i : pos z a c) (j : pos z a d)
    (k : pos z b c) (l : pos z b d) : False := by
  obtain ⟨x,r,s⟩ := p
  have n := on_wall (cy2 (on_wall i j s)) (cy2 (on_wall k l s)) r
  unfold pos at n
  rw [rep] at n
  exact lt_irrefl _ n

end Plane

end
end ChainLift

/- PlaneLine -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace
noncomputable section

namespace Plane

variable {a b c d e f g h z : E3} {r s t u : ℝ}

lemma coords (ha : sky a) (hb : sky b) (e : a ≠ b) :
    b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
  by_contra! h
  have h0 := (sub_eq_zero.mp h.1).symm
  have h1 := (sub_eq_zero.mp h.2).symm
  apply e
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact ha.trans hb.symm

theorem line (ha : sky a) (hb : sky b) (e : a ≠ b)
    (p : ar a b c = 0) (q : ar a b d = 0) (r : ar a b f = 0) : ar c d f = 0 := by
  rcases coords ha hb e with h|h
  · apply (mul_eq_zero.mp (show (b 0 - a 0) * ar c d f = 0 from ?_)).resolve_left h
    unfold ar at *
    linear_combination (f 0-d 0)*p + (c 0-f 0)*q + (d 0-c 0)*r
  · apply (mul_eq_zero.mp (show (b 1 - a 1) * ar c d f = 0 from ?_)).resolve_left h
    unfold ar at *
    linear_combination (f 1-d 1)*p + (c 1-f 1)*q + (d 1-c 1)*r

lemma ground (ha : sky a) (hb : sky b) (p : z ∈ segment ℝ a b) : sky z := by
  rw [segment_eq_image] at p
  obtain ⟨t,_,rfl⟩ := p
  unfold sky at *
  simp [PiLp.add_apply,PiLp.smul_apply,ha,hb]

lemma on_axis (h : z ∈ segment ℝ a b) : ar a b z = 0 := by
  rw [segment_eq_image] at h
  obtain ⟨t,_,rfl⟩ := h
  rw [ar_scale,refl,rep]
  ring

lemma segzero (h : 0 < ar a b c) (k : ar a b d ≤ 0) :
    ∃ x ∈ segment ℝ c d, ar a b x = 0 := by
  let t := ar a b c / (ar a b c-ar a b d)
  have r : 0 < ar a b c-ar a b d := by linarith
  have y : t ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg h.le r.le,
    (div_le_one r).mpr (by linarith)⟩
  refine ⟨(1-t) • c + t • d, ?_, ?_⟩
  · rw [segment_eq_image]
    exact ⟨t,y,rfl⟩
  rw [ar_scale]
  dsimp [t]
  field_simp
  ring

lemma signed_seg (h : pos a b c) (k : ∀ x ∈ segment ℝ c d, ar a b x ≠ 0) : pos a b d := by
  by_contra q
  obtain ⟨x,hx,m⟩ := segzero h (not_lt.mp q)
  exact k x hx m

lemma axis_hit (p : ¬wall a b c d) (n : ¬wall b a c d) :
    ∃ x ∈ segment ℝ c d, ar a b x = 0 := by
  by_contra! bad
  have u : ar a b c ≠ 0 := bad _ (left_mem_segment ℝ c d)
  rcases lt_or_gt_of_ne u with h|h
  · have neg (v : E3) : ar b a v = -ar a b v := by rw [spin,back a]
    have q : pos b a c := by unfold pos;rw [neg];linarith
    refine n ⟨q, signed_seg q ?_⟩
    intro x hx
    rw [neg]
    exact neg_ne_zero.mpr (bad x hx)
  exact p ⟨h,signed_seg h bad⟩

end Plane

end
end ChainLift

/- PlaneSeparate -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace
noncomputable section

namespace Plane

variable {a b c d e f g h z : E3} {r s t u : ℝ}

lemma positive_block (p : pos z a c)
    (h : ∀ x ∈ segment ℝ a b, ∀ y ∈ segment ℝ c d, ar z x y ≠ 0) :
    block z a b c d := by
  have j := signed_seg (d:=d) p (h a (left_mem_segment ℝ a b))
  have r {v : E3} (hv : v ∈ segment ℝ c d) (q : pos z a v) : pos z b v := by
    apply cyc
    refine signed_seg (a:=v) (b:=z) (cy2 q) ?_
    intro x hx
    rw [spin v z x]
    exact h x hx v hv
  exact ⟨p,j,r (left_mem_segment ℝ c d) p,r (right_mem_segment ℝ c d) j⟩

lemma either_block (h : ∀ x ∈ segment ℝ a b, ∀ y ∈ segment ℝ c d, ar z x y ≠ 0) :
    block z a b c d ∨ block z c d a b := by
  rcases lt_or_gt_of_ne (h _ (left_mem_segment _ _ _) _ (left_mem_segment _ _ _)) with v|v
  · have u : pos z c a := by unfold pos;rw [back z c a];exact neg_pos.mpr v
    apply Or.inr
    apply positive_block u
    intro p hp q hq
    rw [back z p q]
    exact neg_ne_zero.mpr (h q hq p hp)
  exact Or.inl (positive_block v h)

lemma all_on_line {x y : E3} (ha : sky a) (hb : sky b) (e : a ≠ b)
    (hx : ar a b x = 0) (hy : ar a b y = 0) (g : z ∈ segment ℝ a b) :
    ar x y z = 0 :=
  line ha hb e hx hy (on_axis g)

lemma block_of_line {x y : E3}
    (hx : sky x) (hy : sky y) (ne : x ≠ y) (nz : ar x y z ≠ 0)
    (ha : sky a) (hb : sky b) (hc : sky c) (hd : sky d)
    (one : ∀ p ∈ segment ℝ a b, ar x y p = 0)
    (two : ∀ q ∈ segment ℝ c d, ar x y q = 0) (no : ¬meet a b c d) :
    block z a b c d ∨ block z c d a b := by
  apply either_block
  intro p hp q hq f
  have n : p ≠ q := by rintro rfl;exact no ⟨p,hp,hq⟩
  have k := line hx hy ne (one p hp) (two q hq) (rep x y)
  have u := line hx hy ne (one p hp) (two q hq) (refl x y)
  apply nz
  rw [spin] at f
  exact line (ground ha hb hp) (ground hc hd hq) n k u f

theorem separate {i j k : E3} (nz : ar i j k ≠ 0)
    (ha : sky a) (hb : sky b) (hc : sky c) (hd : sky d)
    (ab : a ≠ b) (cd : c ≠ d) (no : ¬meet a b c d) : apart i j k a b c d := by
  unfold apart
  apply or_iff_not_imp_left.mpr
  intro u
  apply or_iff_not_imp_left.mpr
  intro v
  apply or_iff_not_imp_left.mpr
  intro r
  apply or_iff_not_imp_left.mpr
  intro s
  obtain ⟨x,hx,X⟩ := axis_hit r s
  obtain ⟨y,hy,Y⟩ := axis_hit u v
  have eq : x ≠ y := by rintro rfl;exact no ⟨x,hx,hy⟩
  have sx := ground ha hb hx
  have sy := ground hc hd hy
  have one := fun p (h : p ∈ segment ℝ a b) => all_on_line ha hb ab (on_axis hx) Y h
  have two := fun q (h : q ∈ segment ℝ c d) => all_on_line hc hd cd X (on_axis hy) h
  by_cases t : ar x y i = 0
  · by_cases w : ar x y j = 0
    · have m : ar x y k ≠ 0 := fun n => nz (line sx sy eq t w n)
      exact Or.inr (Or.inr (Or.inr (Or.inr
        (block_of_line sx sy eq m ha hb hc hd one two no))))
    have h := block_of_line sx sy eq w ha hb hc hd one two no
    exact Or.inr (Or.inr (h.imp_right Or.inl))
  exact (block_of_line sx sy eq t ha hb hc hd one two no).imp_right Or.inl

end Plane

end
end ChainLift

/- PlaneRatios -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace
noncomputable section

namespace Plane

variable {a b c d e f g h z : E3} {r s t u : ℝ}


def loc (a b : E3) (t : ℝ) : E3 := (1-t) • a + t • b

lemma loc_zero (a b : E3) : loc a b 0 = a := by simp [loc]
lemma loc_one (a b : E3) : loc a b 1 = b := by simp [loc]

lemma via_loc (a b : E3) (p : r < s) (q : s < t) :
    via (loc a b r) (loc a b s) (loc a b t) := by
  let x := (s-r)/(t-r)
  have d : 0 < t-r := sub_pos.mpr (p.trans q)
  refine ⟨x,div_pos (sub_pos.mpr p) d,(div_lt_one d).mpr (by linarith),?_⟩
  have k : x * (t-r) = s-r := div_mul_cancel₀ _ d.ne'
  unfold loc
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,add_add_add_comm,
    ← add_smul,← add_smul]
  congr 2 <;> linarith

lemma loc_of_zero (ha : sky a) (hb : sky b) (e : a ≠ b) (hc : sky c)
    (p : ar a b c = 0) : ∃ t, c = loc a b t := by
  suffices ∃ t : ℝ, (b 0 - a 0) * t = c 0 - a 0 ∧ (b 1 - a 1) * t = c 1 - a 1 by
    obtain ⟨t,x,y⟩ := this
    use t
    ext i
    simp only [loc,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    fin_cases i
    · change c 0 = (1-t)*a 0 + t*b 0;linarith
    · change c 1 = (1-t)*a 1 + t*b 1;linarith
    · change c 2 = (1-t)*a 2 + t*b 2
      unfold sky at *
      simp only [ha,hb,hc,mul_zero,add_zero]
  unfold ar at p
  rcases coords ha hb e with z|z
  · refine ⟨(c 0 - a 0) / (b 0 - a 0), by field_simp, ?_⟩
    field_simp
    linarith
  refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_, by field_simp⟩
  field_simp
  linarith

lemma via.mem (p : via a b c) : b ∈ segment ℝ a c := by
  obtain ⟨t,x,y,rfl⟩ := p
  rw [segment_eq_image]
  exact ⟨t,⟨x.le,y.le⟩,rfl⟩

lemma via.sign (p : via a b c) (z : E3) :
    ∃ t : ℝ, 0 < t ∧ ar z a b = t * ar z a c := by
  obtain ⟨t,x,_,rfl⟩ := p
  exact ⟨t,x,by rw [ar_scale,refl,mul_zero,zero_add]⟩

structure Order (L O T J : E3) : Prop where
  first : via L O T
  left : via L O J
  right : via L T J
  last : via O T J

lemma ordered (a b : E3) (p : r < 0) (q : 1 < s) :
    Order (loc a b r) a b (loc a b s) := by
  constructor
  · simpa only [loc_zero,loc_one] using via_loc a b p one_pos
  · simpa only [loc_zero] using via_loc a b p (zero_lt_one.trans q)
  · simpa only [loc_one] using via_loc a b (p.trans one_pos) q
  simpa only [loc_zero,loc_one] using via_loc a b zero_lt_one q

theorem order_of (ha : sky a) (hb : sky b) (ab : a ≠ b) (hc : sky c) (hd : sky d)
    (k : ar a b c = 0) (l : ar a b d = 0)
    (x : c ∉ segment ℝ a b) (y : d ∉ segment ℝ a b)
    (m : ar a z c * ar a z d < 0) : Order c a b d ∨ Order d a b c := by
  obtain ⟨r,rfl⟩ := loc_of_zero ha hb ab hc k
  obtain ⟨s,rfl⟩ := loc_of_zero ha hb ab hd l
  have n : r*s < 0 := by
    simp only [loc,ar_scale,rep,mul_zero,zero_add] at m
    rw [show r*ar a z b*(s*ar a z b)=r*s*(ar a z b)^2 by ring] at m
    by_contra! q
    exact (mul_nonneg q (sq_nonneg _)).not_gt m
  have outside {t : ℝ} (p : loc a b t ∉ segment ℝ a b) (h : 0 < t) : 1 < t := by
    by_contra! j
    rw [segment_eq_image] at p
    exact p ⟨t,⟨h.le,j⟩,rfl⟩
  rcases mul_neg_iff.mp n with h|h
  · exact Or.inr (ordered a b h.2 (outside x h.1))
  exact Or.inl (ordered a b h.1 (outside y h.2))

lemma via.split (h : via a b c) {x : E3} (hx : x ∈ segment ℝ a c) :
    x ∈ segment ℝ a b ∨ x ∈ segment ℝ b c := by
  obtain ⟨t,s,r,rfl⟩ := h
  rw [segment_eq_image] at hx
  obtain ⟨u,p,rfl⟩ := hx
  rcases p.1.eq_or_lt with v|v
  · subst u
    exact Or.inl (by simpa using left_mem_segment ℝ a ((1-t) • a + t • c))
  rcases p.2.eq_or_lt with q|q
  · subst u
    exact Or.inr (by simpa using right_mem_segment ℝ ((1-t) • a + t • c) c)
  rcases lt_trichotomy u t with j|j|j
  · exact Or.inl (by have h := (via_loc a c v j).mem;rw [loc_zero] at h;exact h)
  · subst u
    exact Or.inl (right_mem_segment _ _ _)
  exact Or.inr (by have h := (via_loc a c j q).mem;rw [loc_one] at h;exact h)

end Plane

end
end ChainLift

/- PlaneHits -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace
noncomputable section

namespace Plane

variable {a b c d e f g h z : E3} {r s t u : ℝ}


def hits (a b c d e f : E3) := meet a b c d ∨ meet a b d e ∨ meet a b e f
def both (o u i t v w h : E3) :=
  meet o u t v ∨ meet o u v w ∨ meet o u w h ∨
  meet u i t v ∨ meet u i v w ∨ meet u i w h

def long (x c d e f : E3) := x ∈ segment ℝ c d ∨ x ∈ segment ℝ d e ∨ x ∈ segment ℝ e f
def short (x o u e : E3) := x ∈ segment ℝ o u ∨ x ∈ segment ℝ u e

/-- The two outer pieces in a reflected diagram meet on opposite sides. -/
def divided (o u e t v w h : E3) : Prop :=
  (∃ x, short x o u e ∧ long x t v w h ∧ 0 < ar o t x) ∧
  (∃ y, short y o u e ∧ long y t v w h ∧ ar o t y < 0)

lemma hits_of {x : E3} (p : x ∈ segment ℝ a b) (q : long x c d e f) : hits a b c d e f := by
  rcases q with q|q|q
  · exact Or.inl ⟨x,p,q⟩
  · exact Or.inr (Or.inl ⟨x,p,q⟩)
  exact Or.inr (Or.inr ⟨x,p,q⟩)

lemma hits.first (p : hits a b c d e f) (g : E3) : both a b g c d e f := by
  rcases p with p|p|p
  · exact Or.inl p
  · exact Or.inr (Or.inl p)
  exact Or.inr (Or.inr (Or.inl p))

lemma hits.second (p : hits a b c d e f) (g : E3) : both g a b c d e f :=
  Or.inr (Or.inr (Or.inr p))

lemma on_left (p : 0 ≤ ar a b c) (q : 0 ≤ ar a b d) (u : z ∈ segment ℝ c d) :
    0 ≤ ar a b z := by
  rw [segment_eq_image] at u
  obtain ⟨t,h,rfl⟩ := u
  rw [ar_scale]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) p) (mul_nonneg h.1 q)

lemma on_right (p : ar a b c ≤ 0) (q : ar a b d ≤ 0) (u : z ∈ segment ℝ c d) :
    ar a b z ≤ 0 := by
  rw [segment_eq_image] at u
  obtain ⟨t,h,rfl⟩ := u
  rw [ar_scale]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.2) p)
    (mul_nonpos_of_nonneg_of_nonpos h.1 q)

variable {o i v w x y : E3}

lemma screen (u : ar a b o = 0) (s : 0 ≤ ar a b c)
    (h1 : short x o c d) (h2 : short y o c d)
    (p : long x e f v w) (q : long y e f v w)
    (gx : 0 < ar a b x) (gy : ar a b y < 0) :
    ar a b c ≠ 0 ∧ ∃ i, via c i d ∧ ar a b i = 0 ∧
      both o c i e f v w ∧ hits i d e f v w := by
  have sy : y ∈ segment ℝ c d := h2.resolve_left
    (fun r => gy.not_ge (on_left u.ge s r))
  have neg : ar a b d < 0 := by
    by_contra! r
    exact gy.not_ge (on_left s r sy)
  have pos : 0 < ar a b c := by
    by_contra! r
    rcases h1 with z|z
    · exact gx.not_ge (on_right u.le r z)
    exact gx.not_ge (on_right r neg.le z)
  have diff := sub_pos.mpr (neg.trans pos)
  let t := ar a b c / (ar a b c - ar a b d)
  let i := loc c d t
  have sub : via c i d := ⟨t,div_pos pos diff,(div_lt_one diff).mpr (by linarith),rfl⟩
  have ze : ar a b i = 0 := by
    unfold i loc t
    rw [ar_scale]
    field_simp
    ring
  refine ⟨pos.ne',i,sub,ze,?_,?_⟩
  · rcases h1 with r|r
    · exact (hits_of r p).first _
    have k := (sub.split r).resolve_right (fun n => gx.not_ge (on_right ze.le neg.le n))
    exact (hits_of k p).second _
  exact hits_of ((sub.split sy).resolve_left (fun n => gy.not_ge (on_left s ze.ge n))) q

lemma divided.split (ob : divided o c d e f v w) :
    ar o e c ≠ 0 ∧ ∃ i, via c i d ∧ ar o e i = 0 ∧
      both o c i e f v w ∧ hits i d e f v w := by
  obtain ⟨⟨x,x1,x2,x3⟩,⟨y,y1,y2,y3⟩⟩ := ob
  rcases le_total 0 (ar o e c) with t|t
  · exact screen (rep o e) t x1 y1 x2 y2 x3 y3
  have r (z : E3) : ar e o z = -ar o e z := by rw [spin,back o]
  have z := screen (refl e o) (by rw [r];exact neg_nonneg.mpr t)
    y1 x1 y2 x2 (by rw [r]; exact neg_pos.mpr y3) (by rw [r];exact neg_neg_of_pos x3)
  simpa only [r,ne_eq,neg_eq_zero] using z

end Plane

end
end ChainLift

/- PlaneAxis -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace
noncomputable section

namespace Plane

variable {a b c d e f g h z : E3} {r s t u : ℝ}

variable {o i j v w x y : E3} {R D : E3 → E3}

/-- Properties of reflection in the line through two given points. -/
structure Axis (o t : E3) (R : E3 → E3) : Prop where
  rev : reverses R
  inv : ∀ p, R (R p) = p
  flat : ∀ p, sky p → sky (R p)
  straight : ∀ p q r, via p q r → via (R p) (R q) (R r)
  axis : ∀ p, sky p → ar o t p = 0 → R p = p

/-- Planar information obtained from a blocked pivot. Arc U,E rotates. -/
structure Mark (o t u e v w h : E3) (R : E3 → E3) (i : E3) : Prop where
  nc : ar o t u ≠ 0
  plane : sky i
  inline : ar o t i = 0
  fix : R i = i
  src : via u i e
  image : via (R u) i (R e)
  outside : i ∉ segment ℝ o t
  first : both o (R u) i t v w h
  last : hits i (R e) t v w h

lemma Axis.left (m : Axis o b R) (ha : sky o) : R o = o := m.axis o ha (rep _ _)
lemma Axis.right (m : Axis o b R) (hb : sky b) : R b = b := m.axis b hb (refl _ _)

lemma marked (m : Axis o b R) (ho : sky o) (hb : sky b) (hc : sky c) (hd : sky d)
    (p : ¬meet c d o b) (q : divided o (R c) (R d) b e f g) :
    ∃ i, Mark o b c d e f g R i := by
  obtain ⟨n,i,sub,eq,r,s⟩ := q.split
  have vi := ground (m.flat _ hc) (m.flat _ hd) sub.mem
  have fx := m.axis i vi eq
  have ori := m.straight _ _ _ sub
  rw [m.inv,m.inv,fx] at ori
  have z := m.rev o b c
  rw [m.left ho,m.right hb] at z
  have y : ar o b c ≠ 0 := by
    intro w
    exact n (z.trans (by simp [w]))
  exact ⟨i,y,vi,eq,fx,ori,sub,fun w => p ⟨i,ori.mem,w⟩,r,s⟩

lemma Mark.ne (k : Mark o b c d e f g R i) : o ≠ b := by
  intro h
  apply k.nc
  rw [h,spin,rep]

lemma Mark.nz (k : Mark o b c d e f g R i) (ho : sky o) (_hb : sky b) :
    ar o i c ≠ 0 := by
  intro n
  have y : o ≠ i := by
    rintro rfl
    exact k.outside (left_mem_segment _ _ _)
  apply k.nc
  have z : ar o i b = 0 := by rw [back,k.inline,neg_zero]
  exact line ho k.plane y (rep _ _) z n

lemma Mark.turn (k : Mark o b c d e f g R i) (ho : sky o) (hb : sky b) :
    ar o c d ≠ 0 := by
  obtain ⟨t,_,eq⟩ := k.src.sign o
  intro h
  apply k.nz ho hb
  rw [back,eq,h,mul_zero,neg_zero]

lemma Mark.order {c' d' e' f' g' : E3}
    (k : Mark o b c d e f g R i) (k' : Mark o b c' d' e' f' g' D j)
    (ho : sky o) (hb : sky b) (n : ar o c j * ar o c i < 0) :
    Order i o b j ∨ Order j o b i :=
  order_of ho hb k.ne k.plane k'.plane k.inline k'.inline k.outside k'.outside
    (z:=c) (by rw [mul_comm];exact n)

lemma Mark.same {e' f' g' : E3}
    (k : Mark o b c d e f g R i) (k' : Mark o b c h e' f' g' D j)
    (ho : sky o) (hb : sky b) (r : ar o c h = -ar o c d) :
    Order i o b j ∨ Order j o b i := by
  obtain ⟨x,xp,xe⟩ := k.src.sign o
  obtain ⟨y,yp,ye⟩ := k'.src.sign o
  apply k.order k' ho hb
  rw [ye,xe,r,show y * -ar o c d * (x * ar o c d) = -(x*y*(ar o c d)^2) by ring]
  exact neg_neg_of_pos (mul_pos (mul_pos xp yp) (sq_pos_of_ne_zero (k.turn ho hb)))

lemma Mark.opposite {e' f' g' : E3}
    (m : Axis o b R) (k : Mark o b c d e f g R i) (k' : Mark o b (R c) h e' f' g' R j)
    (ho : sky o) (hb : sky b) (r : ar o (R c) h = ar o c d) :
    Order i o b j ∨ Order j o b i := by
  obtain ⟨x,xp,xe⟩ := k.src.sign o
  obtain ⟨y,yp,ye⟩ := k'.src.sign o
  have z := m.rev o c j
  rw [m.left ho,k'.fix] at z
  apply k.order k' ho hb
  rw [show ar o c j = -(ar o (R c) j) by rw [z, neg_neg],ye,xe,r,
    show -(y * ar o c d) * (x * ar o c d) = -(x*y*(ar o c d)^2) by ring]
  exact neg_neg_of_pos (mul_pos (mul_pos xp yp) (sq_pos_of_ne_zero (k.turn ho hb)))

lemma Mark.unique (k : Mark o b c d e f g R i)
    (sj : sky j) (tj : ar o b j = 0) (vj : via c j d) (ho : sky o) (hb : sky b)
    (hc : sky c) (hd : sky d) : i = j := by
  by_contra q
  have ne : c ≠ d := by
    intro h
    exact k.turn ho hb (h ▸ refl o d)
  have off := line hc hd ne (on_axis k.src.mem) (on_axis vj.mem) (rep c d)
  have ox := line ho hb k.ne k.inline tj (rep _ _)
  have bx := line ho hb k.ne k.inline tj (refl _ _)
  exact k.nc (line k.plane sj q ox bx off)

lemma Mark.reflect (m : Axis o b R) (k : Mark o b (R c) (R d) e f g R i)
    (ho : sky o) (hb : sky b) :
    ar o b c ≠ 0 ∧ via c i d ∧ i ∉ segment ℝ o b := by
  have r := m.rev o b c
  rw [m.left ho,m.right hb] at r
  have t := k.image
  rw [m.inv,m.inv] at t
  exact ⟨fun z => k.nc (by rw [r,z,neg_zero]), t, k.outside⟩

end Plane

end
end ChainLift

/- PlaneScene -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
noncomputable section
namespace Plane

/-- Simple figures. The edges are UE, OU, OT, TV, VW, WH as unoriented segments. -/
structure Figure (O U E T V W H : E3) : Prop where
  sO : sky O
  sU : sky U
  sE : sky E
  sT : sky T
  sV : sky V
  sW : sky W
  sH : sky H
  nUE : U ≠ E
  nOU : O ≠ U
  nOT : O ≠ T
  nTV : T ≠ V
  nVW : V ≠ W
  nWH : W ≠ H
  dUEOT : ¬meet U E O T
  dTVUE : ¬meet T V U E
  dUEVW : ¬meet U E V W
  dUEWH : ¬meet U E W H
  dTVOU : ¬meet T V O U
  dOUVW : ¬meet O U V W
  dOUWH : ¬meet O U W H
  dOTVW : ¬meet O T V W
  dOTWH : ¬meet O T W H
  dWHTV : ¬meet W H T V

structure Scene (O U E T V W H : E3) (R D : E3 → E3) (I K : E3) : Prop where
  fig : Figure O U E T V W H
  near : Axis O T R
  far : Axis V T D
  front : Mark O T U E V W H R I
  back : Mark V T W H O U E D K

variable {O T U E V W H G L J K P I Q A B : E3} {R D : E3 → E3}

lemma Figure.aUEOT (f : Figure O U E T V W H) {x y z : E3} (p : ar x y z ≠ 0) :
    apart x y z U E O T :=
  separate p f.sU f.sE f.sO f.sT f.nUE f.nOT f.dUEOT

lemma Figure.aTVUE (f : Figure O U E T V W H) {x y z : E3} (p : ar x y z ≠ 0) :
    apart x y z T V U E :=
  separate p f.sT f.sV f.sU f.sE f.nTV f.nUE f.dTVUE

lemma Figure.aUEVW (f : Figure O U E T V W H) {x y z : E3} (p : ar x y z ≠ 0) :
    apart x y z U E V W :=
  separate p f.sU f.sE f.sV f.sW f.nUE f.nVW f.dUEVW

lemma Figure.aUEWH (f : Figure O U E T V W H) {x y z : E3} (p : ar x y z ≠ 0) :
    apart x y z U E W H :=
  separate p f.sU f.sE f.sW f.sH f.nUE f.nWH f.dUEWH

lemma Figure.aTVOU (f : Figure O U E T V W H) {x y z : E3} (p : ar x y z ≠ 0) :
    apart x y z T V O U :=
  separate p f.sT f.sV f.sO f.sU f.nTV f.nOU f.dTVOU

lemma Figure.aOUVW (f : Figure O U E T V W H) {x y z : E3} (p : ar x y z ≠ 0) :
    apart x y z O U V W :=
  separate p f.sO f.sU f.sV f.sW f.nOU f.nVW f.dOUVW

lemma Figure.aOUWH (f : Figure O U E T V W H) {x y z : E3} (p : ar x y z ≠ 0) :
    apart x y z O U W H :=
  separate p f.sO f.sU f.sW f.sH f.nOU f.nWH f.dOUWH

lemma Figure.aOTVW (f : Figure O U E T V W H) {x y z : E3} (p : ar x y z ≠ 0) :
    apart x y z O T V W :=
  separate p f.sO f.sT f.sV f.sW f.nOT f.nVW f.dOTVW

lemma Figure.aOTWH (f : Figure O U E T V W H) {x y z : E3} (p : ar x y z ≠ 0) :
    apart x y z O T W H :=
  separate p f.sO f.sT f.sW f.sH f.nOT f.nWH f.dOTWH

lemma Figure.aWHTV (f : Figure O U E T V W H) {x y z : E3} (p : ar x y z ≠ 0) :
    apart x y z W H T V :=
  separate p f.sW f.sH f.sT f.sV f.nWH f.nTV f.dWHTV

end Plane
end
end ChainLift

/- PlaneCollide -/
namespace ChainLift
open OMA.S_fixed_angle_chain_flat_state_connected
open scoped RealInnerProductSpace
noncomputable section

namespace Plane

variable {a b c d e f g h z : E3} {r s t u : ℝ}
variable {O T U E V W H G L J K P I Q A B : E3} {R D : E3 → E3}


lemma meet.extend (k : meet a b c d) (r : via a b e) : meet a e c d := by
  obtain ⟨x,h,q⟩ := k
  exact ⟨x,(convex_segment (𝕜:=ℝ) a e).segment_subset (left_mem_segment ℝ a e) r.mem h,q⟩

lemma meet.extend' (k : meet b e c d) (r : via a b e) : meet a e c d := by
  obtain ⟨x,h,q⟩ := k
  exact ⟨x,(convex_segment (𝕜:=ℝ) a e).segment_subset r.mem (right_mem_segment ℝ a e) h,q⟩

lemma both.drop (k : both O U I T V W H) (p : Figure O U E T V W H) :
    hits U I T V W H := by
  exact ((k.resolve_left (fun v => p.dTVOU v.symm)).resolve_left p.dOUVW).resolve_left p.dOUWH

lemma both_tip {F : E3} (k : both O U I T V W F) (p : Figure O U E T V W H)
    (r : via U I E) : meet O U W F ∨ meet U I W F := by
  rcases k with s|s|s|s|s|s
  · exact False.elim (p.dTVOU s.symm)
  · exact False.elim (p.dOUVW s)
  · exact Or.inl s
  · exact False.elim (p.dTVUE (meet.extend s r).symm)
  · exact False.elim (p.dUEVW (meet.extend s r))
  exact Or.inr s

lemma hits_tip {F : E3} (k : hits I E T V W F) (p : Figure O U E T V W H)
    (r : via U I E) : meet I E W F := by
  rcases k with s|s|s
  · exact False.elim (p.dTVUE (meet.extend' s r).symm)
  · exact False.elim (p.dUEVW (meet.extend' s r))
  exact s

end Plane

end
end ChainLift

#print axioms ChainLift.Plane.affine
#print axioms ChainLift.Plane.plucker
#print axioms ChainLift.Plane.line
#print axioms ChainLift.Plane.separate
#print axioms ChainLift.Plane.order_of
#print axioms ChainLift.Plane.divided.split
#print axioms ChainLift.Plane.marked
#print axioms ChainLift.Plane.Mark.same
#print axioms ChainLift.Plane.Mark.opposite

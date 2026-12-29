import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3

-- Step fermionic-k-body-purity-slater-maximal.R1.H2.R3.H1: hypothesis H1 of reduction fermionic-k-body-purity-slater-maximal.R1.H2.R3
-- Credit: @bigdog69-lab
-- H1 := ∀ k : ℕ, (k=15 ∨ 18 ≤ k ∧ k ≤ 33) →     ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →       (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧         (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (((∑ r : Fin (k+1), if r.val ≤ b.val then           (-1:ℤ)^r.val * (i.val.choose r.val:ℤ) * ((k-x.val+i.val).choose r.val:ℤ) *             ((k-i.val).choose (b.val-r.val):ℤ)           else 0) : ℤ) : ℝ)) ∧         (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧         (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →       W 0 0 ≤ ((k+k).choose k:ℝ)

/-!
Integer certificates for symmetric middle-cut matrices.
@bigdog69-lab with OpenAI Codex (GPT-6), December 2026.
Uses the inequalities of the merged parent and Aquila section 8,
https://hexagonmath.org/2612.05730. Acknowledgments to @mrjohnson27
for the parent expansion and @retiredrats for the parity observation.
Our earlier standalone verification and certificate data are at
https://github.com/bigdog69-lab/open-math-agents/tree/640283b8036c32b58607386641684ab312b79bee/research/chemistry/purity

Each P is the upper triangle of a skew matrix packed row by row.
The Boolean test is sufficient by local_bound. Skew terms cancel
against W, leaving the upper bound at the origin. Every test uses
exact integer arithmetic checked by the kernel.
-/

namespace JointCode

def fac : ℕ → ℕ
  | 0 => 1
  | q+1 => fac q * (q+1)

def bin (q s : ℕ) : ℕ :=
  if q < s then 0 else fac q / (fac s * fac (q-s))

def total : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | q+1, f => total q f + f q

def every : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | q+1, f => (every q f && f q)

def unpack (width bits b : ℕ) : ℤ :=
  (((bits >>> (width*b)) % (1 <<< width) : ℕ) : ℤ) - ((1 <<< (width-1) : ℕ) : ℤ)

def weight (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
  total (i+1) fun j =>
    ((-1:ℤ)^j * (bin i j:ℤ) * (bin (h+i) j:ℤ)) *
      total (m-i+1) fun t => g (j+t) * (bin (m-i) t:ℤ)

def test (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
  every (m+1) fun i =>
    if x=y ∧ i%2 ≠ x%2 then true
    else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ weight m (y-x) i g)

end JointCode

section
open BigOperators
open OMA.S_fermionic_k_body_purity_slater_maximal
open JointCode Finset
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

noncomputable section
namespace JointAquila
variable {N n k a c b r d : ℕ}

lemma fac_eq (n : ℕ) : fac n=n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac,ih,Nat.factorial_succ,Nat.mul_comm]

lemma bin_eq (n j : ℕ) : bin n j=n.choose j := by
  unfold bin
  split
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  rw [fac_eq,fac_eq,fac_eq,Nat.choose_eq_factorial_div_factorial (by omega : j ≤ n)]

lemma total_eq (n : ℕ) (f : ℕ → ℤ) : total n f=∑ i ∈ range n,f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

lemma every_ok {m : ℕ} {f : ℕ → Bool} (h : every m f=true) (i : ℕ) (hi : i < m) :
    f i=true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with g|g
    · exact ih h.1 g
    · exact g.symm ▸ h.2

lemma move_sum {m i j : ℕ} (hj : j ≤ i) (hi : i ≤ m) (g : ℕ → ℤ) :
    (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
      ∑ b ∈ range (m+1), if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0 := by
  let f (b : ℕ) := if j ≤ b then g b * ((m-i).choose (b-j):ℤ) else 0
  have e : (∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)) =
      ∑ b ∈ (range (m-i+1)).image (fun t => j+t), f b := by
    rw [sum_image (by intro a _ b _ he; exact Nat.add_left_cancel he)]
    simp [f]
  rw [e]
  apply sum_subset
  · intro b hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    have := mem_range.mp ht
    exact mem_range.mpr (by omega)
  · intro b hb hn
    by_cases h : j ≤ b
    · have hlt : m-i < b-j := by
        by_contra e'
        exact hn (mem_image.mpr ⟨b-j,mem_range.mpr (by omega),by omega⟩)
      simp [f,h,Nat.choose_eq_zero_of_lt hlt]
    simp [f,h]

/-- Compute all coefficients with two short one-dimensional sums. -/
lemma weight_eq (m y : ℕ) (x i : Fin (m+1)) (g : ℕ → ℤ) :
    weight m (y-x.val) i.val g =
      ∑ b : Fin (m+1),g b.val * AquilaGeneral.V m y x i b := by
  unfold weight AquilaGeneral.V
  simp_rw [total_eq,bin_eq,Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ)]
  let C (j : ℕ) := (-1:ℤ)^j * (i.val.choose j:ℤ) * ((y-x.val+i.val).choose j:ℤ)
  let f (j b : ℕ) := g b * (if j ≤ b then C j * ((m-i.val).choose (b-j):ℤ) else 0)
  change _ = ∑ j : Fin (m+1),∑ b : Fin (m+1),f j.val b.val
  have hf (j : ℕ) : (∑ b : Fin (m+1),f j b.val) = ∑ b ∈ range (m+1),f j b :=
    Fin.sum_univ_eq_sum_range (f j) (m+1)
  simp_rw [hf]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ b ∈ range (m+1),f j b)]
  trans ∑ j ∈ range (i.val+1),∑ b ∈ range (m+1),f j b
  · apply sum_congr rfl
    intro j hj
    have hji : j ≤ i.val := by have := mem_range.mp hj; omega
    rw [← Finset.mul_sum,move_sum hji (by omega : i.val ≤ m) g,Finset.mul_sum]
    apply sum_congr rfl
    intro b hb
    dsimp [f,C]
    split <;> ring
  · apply sum_subset (range_mono (by omega))
    intro j _ hj
    have hlt : i.val < j := by simp at hj; omega
    simp [f,C,Nat.choose_eq_zero_of_lt hlt]

end JointAquila
end
end

namespace JointCode

abbrev Upper := ℕ → ℕ × ℕ

def coeff (P : Upper) (x b : ℕ) : ℤ :=
  unpack (P x).1 (P x).2 (b-x-1)

def skew (P : Upper) (x b : ℕ) : ℤ :=
  if x<b then coeff P x b else if b<x then -coeff P b x else 0

def addStart (S : ℕ) (P : Upper) (x b : ℕ) : ℤ :=
  skew P x b + (if x=0 ∧ b=0 then (S:ℤ) else 0)

def simple (k S : ℕ) (P : Upper) (x : ℕ) : Bool :=
  test k k x (addStart S P x) S

end JointCode

namespace JointAquila
open JointCode Finset
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
variable {k : ℕ}

theorem local_bound {m : ℕ} (W : ℕ → ℕ → ℝ)
    (rows : ∀ x : Fin (m+1), ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), W x.val b.val = ∑ i, u i * (AquilaGeneral.V m m x i b : ℝ)) ∧
        (x.val=m → 2*W 0 0 - ((m+m).choose m:ℝ) ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=m ∧ i.val%2 ≠ x.val%2 → u i=0))
    (x : Fin (m+1))
    (g : ℕ → ℤ) (T : ℕ) (ok : test m m x.val g T=true) :
    (if x.val=m then (T:ℝ) * (2*W 0 0 - ((m+m).choose m:ℝ)) else 0) ≤
      ∑ b ∈ range (m+1),(g b:ℝ)*W x.val b := by
  obtain ⟨u,hu,hw,hlast,hpar⟩ := rows x
  let wgt (i : Fin (m+1)) : ℤ := weight m (m-x.val) i.val g
  let Q (i : Fin (m+1)) : ℝ := if x.val=m ∧ i=Fin.last m then T else 0
  have h1 (i : Fin (m+1)) : u i * Q i ≤ u i * (wgt i:ℝ) := by
    by_cases e : x.val=m ∧ i.val%2 ≠ x.val%2
    · rw [hpar i e]
      simp
    apply mul_le_mul_of_nonneg_left _ (hu i)
    obtain h := every_ok ok i.val i.isLt
    rw [if_neg e,decide_eq_true_eq] at h
    dsimp [wgt,Q]
    by_cases he : x.val=m ∧ i=Fin.last m
    · have h' : x.val=m ∧ i.val=m := ⟨he.1,congrArg Fin.val he.2⟩
      rw [if_pos he]
      rw [if_pos h'] at h
      exact_mod_cast h
    · have h' : ¬ (x.val=m ∧ i.val=m) := fun hh => he ⟨hh.1,Fin.ext hh.2⟩
      rw [if_neg he]
      rw [if_neg h'] at h
      exact_mod_cast h
  have h2 : (∑ i,u i*Q i) ≤ ∑ i,u i*(wgt i:ℝ) := sum_le_sum fun i _=>h1 i
  refine le_trans ?_ (h2.trans_eq ?_)
  · by_cases e : x.val=m
    · simp only [Q, e, true_and, if_true, mul_ite, mul_zero, sum_ite_eq',mem_univ]
      rw [mul_comm (u _)]
      exact mul_le_mul_of_nonneg_left (hlast e) (by positivity)
    · simp [Q,e]
  · rw [← Fin.sum_univ_eq_sum_range (fun b => (g b:ℝ)*W x.val b)]
    simp_rw [hw,wgt,weight_eq,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro i _
    ring

lemma skew_sign (P : Upper) (i j : ℕ) : skew P i j = -skew P j i := by
  rcases lt_trichotomy i j with h|h|h
  · simp [skew,h,not_lt.mpr h.le]
  · simp [skew,h]
  · simp [skew,h,not_lt.mpr h.le]

lemma skew_dot (P : Upper) (W : ℕ → ℕ → ℝ) (hsym : ∀ x b, W x b=W b x) :
    (∑ x ∈ range (k+1), ∑ b ∈ range (k+1), (skew P x b:ℝ)*W x b) = 0 := by
  let Z (x b : ℕ) := (skew P x b:ℝ)*W x b
  have h : (∑ x ∈ range (k+1), ∑ b ∈ range (k+1), Z x b) =
      -(∑ x ∈ range (k+1), ∑ b ∈ range (k+1), Z x b) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro b _
    dsimp only [Z]
    rw [skew_sign P b x, hsym b x, Int.cast_neg, neg_mul]
  change (∑ x ∈ range (k+1), ∑ b ∈ range (k+1), Z x b) = 0
  linarith only [h]

/-- One anchored matrix suffices at the remaining verified middle cuts. -/
theorem simple_middle {S : ℕ} (P : Upper) (hs : 0 < S)
    (h : ∀ x : Fin (k+1), simple k S P x.val=true) :
    ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →
      (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (AquilaGeneral.V k k x i b : ℝ)) ∧
        (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧
        (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →
      W 0 0 ≤ ((k+k).choose k:ℝ) := by
  intro W hsym rows
  have hl (x : ℕ) (hx : x ∈ range (k+1)) :
      (if x=k then (S:ℝ) * (2*W 0 0 - ((k+k).choose k:ℝ)) else 0) ≤
      ∑ b ∈ range (k+1), (addStart S P x b:ℝ)*W x b := by
    let c : Fin (k+1) := ⟨x,mem_range.mp hx⟩
    exact local_bound W rows c (addStart S P x) S (h c)
  have hh := sum_le_sum hl
  have e (x : ℕ) :
      (∑ b ∈ range (k+1), (addStart S P x b:ℝ)*W x b) =
      (∑ b ∈ range (k+1), (skew P x b:ℝ)*W x b) +
      (if x=0 then (S:ℝ)*W 0 0 else 0) := by
    by_cases hx : x=0
    · subst x
      simp [addStart,add_mul,ite_mul,sum_add_distrib]
    simp [addStart,hx]
  simp_rw [e] at hh
  rw [sum_add_distrib,skew_dot P W hsym] at hh
  simp only [sum_ite_eq',mem_range,Nat.lt_succ_self,Nat.succ_pos,if_true,zero_add] at hh
  have hd : W 0 0 ≤ ((k+k).choose k:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (S:ℝ) by exact_mod_cast hs)
    linarith only [hh]
  exact hd

end JointAquila

namespace Short15
open JointCode

def S : ℕ := 100000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (43,72984246191452128795794650900001928330050915043362373144787034711307654972366186696576164116241771718900800259523220714825069546109583222125875263822893182135069461617855352553890763933371000011) else
  if u=1 then (34,97807900718388315772654522993972977699660321219563619095296590123030349213939841575277099052636074249801014462338775081320432007259799889189595) else
  if u=2 then (29,148172631425466461215695361756629921088363048347100838954039590337150022975014972322003007649965369932407970499098) else
  if u=3 then (24,381910323718996744402112125169614498067017834909388148402627792636492172462913478738424) else
  if u=4 then (21,505573763523834787050593164404188015980287396946290773015337452369555) else
  if u=5 then (18,1508752255897229808294662557485998759859724961655685746) else
  if u=6 then (20,241474364321434738817481023280685117713115078262780903) else
  if u=7 then (21,304447013412363458130330303437314533065857061357834) else
  if u=8 then (21,19754623197692671743839604674221057692923945) else
  if u=9 then (21,71238253095056035606647307624558627442) else
  if u=10 then (21,6924833127813470630277102431682) else
  if u=11 then (22,237231143835809306055287097) else
  if u=12 then (22,12355036112910012542) else
  if u=13 then (24,227358330214269) else
  if u=14 then (25,6517151) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 15 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 15 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 15 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 15 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 15 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 15 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 15 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 15 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 15 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 15 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 15 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 15 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 15 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 15 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 15 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 15 S P r=true} := ⟨15, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 16) : simple 15 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property

end Short15

namespace Short18
open JointCode

def S : ℕ := 10000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (49,16121145192547810110442098756842444537842108024829251534596750272204148042476019329683821785218064949141328879614876664434938227035644426211838400188470679560616208183392091582714603542283425180938343073198858703080695515332859723121750463837973109728963225417086085) else
  if u=1 then (41,328748485730313321583380215225305183210400828270445438124978140826965507605633419499750220506980080077809904709029539854763617079583823302122946119438224850432256749399937326687356635624815914028020542374499156) else
  if u=2 then (30,1545172769231286713730539249293142561125719485997309898686101220443508018989211584934367077451467015720783371157229375798663580210796760904626676) else
  if u=3 then (25,46775196802999998704290600490694790367811026256944223085665758948692718358629074753954497367285312689044699667475) else
  if u=4 then (20,132826450527825626649283021018776531088232960908447999584919255235052400736012254775) else
  if u=5 then (21,11782268555894821611895324687477485377337680371603585772561662927757240609486656255) else
  if u=6 then (21,1598915499168684963263969160874843457210468188549430997001319106866559579042) else
  if u=7 then (21,2943010403025996676226339586087127902014371849388734003118415836878416) else
  if u=8 then (21,119695307401923985461087508582394581022722803006611649549300327) else
  if u=9 then (22,306404141354847518328626067550181694005221617671295280875068) else
  if u=10 then (22,18126513807252916466502309157298987080828359593163660) else
  if u=11 then (22,19423646888031466247089287285735417879635953134) else
  if u=12 then (22,588929132675911659186075081323594120578) else
  if u=13 then (22,1127211718676001389820715466754773) else
  if u=14 then (22,41606075633253690665595757) else
  if u=15 then (15,26070169315505) else
  if u=16 then (25,264780622530772) else
  if u=17 then (28,221570367) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 18 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 18 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 18 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 18 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 18 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 18 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 18 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 18 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 18 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 18 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 18 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 18 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 18 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 18 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 18 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 18 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 18 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 18 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 18 S P r=true} := ⟨18, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 19) : simple 18 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property

end Short18

namespace Short19
open JointCode

def S : ℕ := 100000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (52,1307919622726513736761559922350930869647020719290837887193055110020647907597797085646351310811166964510496865684869891258596656761052077897943456554871256894488184791699082230500297401210681941789796003892646416811431104963161198267949202665149659182962286739338604372026801921972573873725199682082) else
  if u=1 then (44,13022707094737637601427743318046985714046920857073868475610960382807500664060713277079760346957397656608853386286883456126215687616460918196560200715972976527124494626657303863327832485494211514027506534093912554376433104064547658568042123) else
  if u=2 then (31,220211147513366769939678019373048039336673399101268216352019623610761627170222557430519817085432896740393229121733775555746147174706125336236390480768137390897) else
  if u=3 then (27,6257803904811261356515541691506396463023578254663132504354228916537734944216641604261929352538033256838252295151743887859523170618) else
  if u=4 then (23,12895060159114996385366717797165232039391654175427325649140107172667625357943305073979530360159972244964) else
  if u=5 then (23,7425772766844603157762115730287313796036851409816714713286000821873066925688363825376928976982857) else
  if u=6 then (23,163681814567620935169549813519006465830110253251691087336670536437230950513289779247793781) else
  if u=7 then (23,101415133566777749547263652536649811678513177410586792080600222464576818187371314001) else
  if u=8 then (23,2395146681750406763553618303086253526132429536209025097798752182052772106566) else
  if u=9 then (23,1442504316626858781315918145311306866593082385436202435668609345787258) else
  if u=10 then (23,33269043750130933451442938789639426936652452413809444945657080) else
  if u=11 then (23,20597186640594150228964051577695023408487965375233789405) else
  if u=12 then (23,465433800492157129813186402708635871142647692344) else
  if u=13 then (23,290962753681441508161673263201239078799579) else
  if u=14 then (23,8587102276042334433425535524664695) else
  if u=15 then (23,4231766028207942737848163757) else
  if u=16 then (21,8568254848438423944) else
  if u=17 then (26,3596722546045896) else
  if u=18 then (31,512530895) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 19 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 19 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 19 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 19 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 19 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 19 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 19 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 19 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 19 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 19 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 19 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 19 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 19 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 19 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 19 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 19 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 19 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 19 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 19 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 19 S P r=true} := ⟨19, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 20) : simple 19 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property

end Short19

namespace Short20
open JointCode

def S : ℕ := 10000000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (59,8210204138307739212125247642274733820150538749461351017155390297596468829326726557524983586827360846775903914363221859767697005749454935601254207931315571501744700233488044070875243537733997261809923239048590409530316584057831403980398272719124430758486009769515542182751795384815391989285112365427161625453723618979398769483420556852190442004453554215709) else
  if u=1 then (50,4758632844353727759184322064591759402952671642645447353996926682593450566572455291251756163876859874514879261466789154834240723710380885876510449264366579716608922037445138816084882306408632863627480394672131841355828538630280484556947356555034123375236533413024666312495879341020214032) else
  if u=2 then (37,150792365792015220863778871875914491352351638824748376123689857914012610031455223997940011985151920219184800179338386948183757828055942994722390976555648565955488438646610743908648225462890603622180196) else
  if u=3 then (34,517673993715984493816268279686895401250644769287877152923764851870639153341869926131972804415730612133120277258485906948492294706741931501444130441756973120015317852847572393) else
  if u=4 then (29,10677041482199128913271232798068257872120532169362695516751252184520802399982337790803197341126520688416113021956747634549651966453189572437) else
  if u=5 then (28,2565144525291146979615613969434349333563477805844688446494157487722419079176376890427475000563859701030136121351066942792309792) else
  if u=6 then (28,1026702497435820594702524045664645345272285061453526355711109352330170411802331831915231589117532149853028566629668747) else
  if u=7 then (28,32272448044233892198526040326819204566344919237211750484754953106662187480490005469309893071490230237732174386) else
  if u=8 then (28,25054282870670305401486799072387640970043192633373442097335379360768163563942355247134641547464439577) else
  if u=9 then (28,409895640470875733566295312912392595137155998351865619636711348550766603841490171894182301234) else
  if u=10 then (28,453619283686454378772582857033702903445389451042731275155892500848343150240678751955) else
  if u=11 then (28,5463389907910569942235409669737428376705051505379998780497962572806088593551) else
  if u=12 then (27,4097964673978250983890955603822222420179728051684193221295972271) else
  if u=13 then (27,674984894029243777374977612747876525501104984436745704417) else
  if u=14 then (26,7451141859533720525303386469992939448034116899) else
  if u=15 then (26,1103277358813829355976671051494838961866) else
  if u=16 then (28,1049863880898876447637084343665013) else
  if u=17 then (29,118674072586050867825062078) else
  if u=18 then (30,186819564383976371) else
  if u=19 then (36,16646071446) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 20 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 20 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 20 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 20 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 20 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 20 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 20 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 20 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 20 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 20 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 20 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 20 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 20 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 20 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 20 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 20 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 20 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 20 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 20 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 20 S P r=true} := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p20 : {r : ℕ // simple 20 S P r=true} := ⟨20, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 21) : simple 20 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property
  · exact p20.property

end Short20

namespace Short21
open JointCode

def S : ℕ := 10000000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (59,4732917611664804529255942940601292053929393847259338423129691028097037005016319163269795473272717844948624405713490569018082425463120035114851785585709300889752243903513905682497540250455270795831118204983660437516352854051383362798113197402463189026356468997472036995613260074801843697648616650005098257987353219895685909141284142811624966539275016114155907594914449401149) else
  if u=1 then (50,5357413102590019347885254520757547787396617581690221129282750199225677206928956457370212765826971824904598078970691201197996707926404142285506598567742584081593720519585486864407567747874750634159469298676518978321336801249385683277264637132985542864630209132209184619142873516063998593842627480659902) else
  if u=2 then (38,11003706026189666190003617608617830691673287787779459125454920281496909068981198933459508111457465311667166994059704691406966325163418311207680508240561543242224770356599275217768054700597141992717343990575527062244413) else
  if u=3 then (34,8692564591725256316531943200276566589459398829136535319573221439974427616960282823289259534566699597921636045998729142023267118610123356820482826738553961945960728912784738429737648753) else
  if u=4 then (28,39073426987916333265177215333574033303805058746294312482974644948910061985510765256177763794995304141703764913130613992711757593225136833712434) else
  if u=5 then (27,9210606311169648990755413140927273836645570518023759835283495663000596138709700760630981374683942449353354700158621179353022769430) else
  if u=6 then (27,12956231407552172048674697921258390947155453174085031346916028113673218701972267716323611543299886013115816134799649662719) else
  if u=7 then (26,32201540033697791957115564139553019708337561473281569069042811666528592679806549847492959118108205687674971294) else
  if u=8 then (26,119224075486875227132216149145304053385786090742875177128342325476640028676507168688054236612220894893) else
  if u=9 then (26,6619012898765652428732459986923178919724812677500984747793684266201510434389733350170519694241) else
  if u=10 then (26,27339391365275125755622420904971159245727466617947709272195403859845290864140544365360) else
  if u=11 then (26,1447140546910951515338817670969446390339911291412275659149717495341726002320887) else
  if u=12 then (26,6659952821396680704528845777052544837444996516791408248513281843523149) else
  if u=13 then (25,1591593429795510206195513138395536388879034939831441617326646) else
  if u=14 then (25,6947829629491933681604346168626065439221040273159837) else
  if u=15 then (23,3346515066582101562715973548229821207067) else
  if u=16 then (25,7062715912030634215939408919334482123) else
  if u=17 then (23,450835688376143091878307011) else
  if u=18 then (27,1855330653598236557036832) else
  if u=19 then (30,884237428457930122) else
  if u=20 then (35,866994122) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 21 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 21 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 21 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 21 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 21 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 21 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 21 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 21 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 21 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 21 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 21 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 21 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 21 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 21 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 21 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 21 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 21 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 21 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 21 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 21 S P r=true} := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p20 : {r : ℕ // simple 21 S P r=true} := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p21 : {r : ℕ // simple 21 S P r=true} := ⟨21, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 22) : simple 21 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property
  · exact p20.property
  · exact p21.property

end Short21

namespace Short22
open JointCode

def S : ℕ := 100000000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (62,201316954286863187447117020762184038776185801265822547716179817495798038264541070533691225608263802592708620420197274953546584116639244447800794942363726539506385064362461847360618729034240288797083649375327229722602106570693067541497357700072073303516420875265847796994577632979111967249136156248019378910349895675430994231567830204556877201627522438326585575032802661339502731251347853826655414465947586132625) else
  if u=1 then (53,55636333140304799671148913648670138553841207967412513856610539753689701152193807902481500571670317418962099236157849988320847698543879822449191715332704976110423647881470317838007679490729410918858307959592454591724816394773600720303196741683287158373636459042029284192713322981338742655728938225842309736533318188852798624932290076788) else
  if u=2 then (42,3662893477350244108743755203168578121932385354453108362263744528602308087588845019149431482152015570692603663280127758276541192364006136066111852030761843086742200736067339442231203271355251455022952840439340208728220089975038944865348496029908898896742) else
  if u=3 then (38,11119595299357182424562001775766583830619955904652300993458535925471061975608531584981538597444002552293722406341463123402807775059395976370468688781453655135905259869165578836136874756579693857432220561143253150059071) else
  if u=4 then (32,107856458742745458353359070427445755880806953874910538661883497745815286111886426106989854833644818549921290448089372057973065734924923663808135884778487859844107101922546245) else
  if u=5 then (29,25400916075923426525071351392070366445813102722143999094632662179130772113256586577438208335812295782430922101699880472140919741275454266151474979294) else
  if u=6 then (28,17557079293335710285941197775295603370391328348188445873161005149965487511417684685309111484125422639165321426316771568003536334576589) else
  if u=7 then (28,2140602955643167546746272637629715628694116362742199480156324290926065294098939862955731419582725196184160168049743943237957205) else
  if u=8 then (27,66737481853489239896171623112539480189079720133836692538904081324439042623880847505126391177530700569386306845685) else
  if u=9 then (27,3947721004119324556133031519201318287398600296759285746480230432230740341751202059560800150390744954254561) else
  if u=10 then (27,4137942069310429969605718203208865413695298923233605771046886185342021458243645747907970077784532) else
  if u=11 then (27,220810842534451263570129697547859351381982695158098705596901759586167796068596559011395228) else
  if u=12 then (27,307850690385694776820317897849179993826709593465305661001335108392233573231355900) else
  if u=13 then (27,11542911960047142660737344090044365855744613053809794838484848364859952712) else
  if u=14 then (27,24638002113028371705833741817119762919922452243715320232714175078) else
  if u=15 then (26,4854367504528442726278074869325253055653082713286513521) else
  if u=16 then (24,5539224689680936461585506350053485325580548) else
  if u=17 then (27,3439041377926070063526415228805245297231) else
  if u=18 then (28,1180722885899061921221601087755310) else
  if u=19 then (30,15344044895846439044486966) else
  if u=20 then (31,4017963350989338877) else
  if u=21 then (36,1426903401) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 22 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 22 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 22 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 22 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 22 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 22 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 22 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 22 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 22 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 22 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 22 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 22 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 22 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 22 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 22 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 22 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 22 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 22 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 22 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 22 S P r=true} := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p20 : {r : ℕ // simple 22 S P r=true} := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p21 : {r : ℕ // simple 22 S P r=true} := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p22 : {r : ℕ // simple 22 S P r=true} := ⟨22, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 23) : simple 22 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property
  · exact p20.property
  · exact p21.property
  · exact p22.property

end Short22

namespace Short23
open JointCode

def S : ℕ := 1000000000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (65,548038637145102402618671073001623072272461720352475429734020098061961570218736227606049972476240894880545712357321366758883991717617066634576757196685452389339977255240721373002364144687996569719364654733339435763366980598103121589902936821085266768998431297912164929196963438529561070375057616992281381493870586674397670330103090271736258456905187693451508621524391941508406096282596492092128461240867403980626876883504778792758121006366909501020776) else
  if u=1 then (56,36976402343581484645424754133404180764919862695828748641066688673736325858052234487055677946392354782267019417288166263537166343018897720925380583232243510391915721320081177519018603480129333913205659796878782563878975188390740375562797931157123549505715390714622191809187204536196118229407140164290457557616845134135416339194371729372667505436609593263722129504282796673) else
  if u=2 then (45,148763841320686214951492169945951501725355937327575951248776035027075433783333919273928051667824207644433505445436149512110763258774692797699590278213623543210603516944544783107369899491725102016712061894124340651124884282736618264774583013803360992863050981144923546744305022966328882) else
  if u=3 then (41,3508457386179107994408359282756745575215605730466467380329863759255574571699449815155991092193556101560421933961236231571096400188543200895480613345902121592525045149294111008904103928866370257256894350966900288085958317866491187449062137333518911) else
  if u=4 then (34,133673954676610421033773662323057799414145579449739605096793069822436511026990867748485505972351345020418727659599463754014036538101313971982012262752478957375638864017597190588484856252756207318) else
  if u=5 then (32,164400311981390738032470949637731768251986164036438852665794786474143536720530009502916024147132903010733443166755747998141633857031827327264683454865844203892899592803917414) else
  if u=6 then (30,273158269191576187476238085485237120781682342458239865133449216309147441060450649833172577958226474660831867249487688824897535587625050875272631422610696) else
  if u=7 then (30,2414293467829022856877285899129866076835538725225606373076932813611417613263279616919031208136858002964283691962180198561179762205737632762324585) else
  if u=8 then (29,16701102347799351664522040193032874682670099029235621211344135332034401836568886112215456901114365210054622031358243448916932680311) else
  if u=9 then (28,9951623724071588389570627578664266779546859716212562740390650783826612592960049088008477697424608301067698974713312427) else
  if u=10 then (28,629803272846715563825076304472945060383499339362784658359155479722390022932999602950689871634145234261027868) else
  if u=11 then (28,138631191411353105405802010187647268934666328254265051638110922392475873253597158280512910314591779621) else
  if u=12 then (28,31886729221840053424827639763830017020902526604806494000448792957276742141173877483495223823) else
  if u=13 then (28,1768787729331681211104054273336104398797999484900999605658703328199641436017433515735) else
  if u=14 then (28,1089022013321943177056063807523275845827439067324903764928499171437412616552) else
  if u=15 then (27,103812019242151483340755153960714782899860646044178610925695143640) else
  if u=16 then (26,1424786660569584305847217133829972251505207113571883319) else
  if u=17 then (24,20329788954649703616625811239024111892016501) else
  if u=18 then (28,1129724651256123903339092910171502499650639) else
  if u=19 then (31,17209632268323509947411637604391790675) else
  if u=20 then (33,124802140294691454637249610526) else
  if u=21 then (37,14591517665186182575709) else
  if u=22 then (38,24292147956) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 23 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 23 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 23 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 23 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 23 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 23 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 23 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 23 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 23 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 23 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 23 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 23 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 23 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 23 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 23 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 23 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 23 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 23 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 23 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 23 S P r=true} := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p20 : {r : ℕ // simple 23 S P r=true} := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p21 : {r : ℕ // simple 23 S P r=true} := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p22 : {r : ℕ // simple 23 S P r=true} := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p23 : {r : ℕ // simple 23 S P r=true} := ⟨23, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 24) : simple 23 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property
  · exact p20.property
  · exact p21.property
  · exact p22.property
  · exact p23.property

end Short23

namespace Short24
open JointCode

def S : ℕ := 10000000000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (69,1601924520261130622996434349419485002949646553671391833131679570477154575368767807645802978106705884647793225946986710854792089984846037159134142054578507899243724687225263272108155438444683933797497652814329083452919968348972534434542112892404159039234811329408647525181100669548906270291344850490001729279921547549450291940029801949083687115274291688800850261644588051662257359842658293527682582710800834467536257294504815783623897511669173183501424381830765327897521232266210082581399564108893361) else
  if u=1 then (59,1572797625728180945289378798769170323396306175294415266815481267640346598140427928613899378834737714422643438895667092011749255948097045581344255585273162594234251699299764316205397467444686754999594780765350507714055834934294599269039659265897718666470683189458048319018382010287245438623241218060840832482208823125540516142256787917210103698956653907962550600510335573046666808372805138036461952374306592933) else
  if u=2 then (49,1618914553961604765091052380333431383964397590383390294060341089760657334718210175194325917520586536290783090682233323515539050974034898687739941963990753629600618704749592501608527206899304958522267081925007875827016923170795908387560527887043818268050231720308080564719312162806942592892003658685599247104660780213863880125) else
  if u=3 then (44,70996115351678249840791505696341017010858477278939357704346318687299727963659745388845308426184067338726480323061484004602166993063590537671709960351828976429947357140447918041787089806854415361867153395980289436527524003191603928039734538485620741224419836288209606748010087610) else
  if u=4 then (36,2878202165037728901520672557134379966665275527417004666913156182834287208155608032019436737293566450564481799796811545267186777458754627906142126181636454684519850644868104866376348142361257873487606502880185260633799) else
  if u=5 then (35,83243880319437123861554763022029193855411641387381086155728891976760636376829638190271494422221527342086659341617659141758547954476448443588643267184656725721637892170297689039629138721374708477010768) else
  if u=6 then (32,53043074041690853456121073084389139460739918503233730527739565851930454708606010974750606701855812121711124919318269792367082928970285328797266771692510942238245059571638009) else
  if u=7 then (31,377042932163385712071031077597760990276516779962931675837442358133475537670226365069207438348718294165604906914345788233358769982721368734976057955465892506406) else
  if u=8 then (30,182716313455079660167865330960921979247419086383190235413464913955083561866011892488903205327277923845675814789587899089209209946421108121947442) else
  if u=9 then (30,2351987601875722501327135499782929374469007255964827180108856784376788120168599286496755997180545280127349267549733208898837286449457290) else
  if u=10 then (30,632300981061875547609684250988472084587624464462965321124931751973773303308546464582938849769151456582691450977290778291519370) else
  if u=11 then (30,1979869191293125612871302883334859876904262910906341650741656674008452222358878322818751346770473907332663821415258032) else
  if u=12 then (30,493929778271048115937827845488701117516742829288305255102461473997483707683334067423658074225742170153805530) else
  if u=13 then (30,1717419854520542857879118996905335897271921857151315283978628071266279048443011014462403501145207857) else
  if u=14 then (30,417640861397712326339050154339463938260924024529444747421711322316165096564764254199067718) else
  if u=15 then (30,1478050320851123791567084775903605681626507649606613870603200673883684622642972148) else
  if u=16 then (29,351272999149904034345999085739822567537980514814871794971440406592771) else
  if u=17 then (28,78766019222094917124932179582704040228003420914918725969411) else
  if u=18 then (29,18409585821529997630670790126109578267956567282323918) else
  if u=19 then (30,1112378312889715156812150645820555500726955171) else
  if u=20 then (34,13858755085551169857625781896632348404933) else
  if u=21 then (32,72007753879921650869720784060) else
  if u=22 then (35,989951089981629830835) else
  if u=23 then (41,2080179647700) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 24 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 24 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 24 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 24 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 24 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 24 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 24 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 24 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 24 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 24 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 24 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 24 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 24 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 24 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 24 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 24 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 24 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 24 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 24 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 24 S P r=true} := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p20 : {r : ℕ // simple 24 S P r=true} := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p21 : {r : ℕ // simple 24 S P r=true} := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p22 : {r : ℕ // simple 24 S P r=true} := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p23 : {r : ℕ // simple 24 S P r=true} := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p24 : {r : ℕ // simple 24 S P r=true} := ⟨24, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 25) : simple 24 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property
  · exact p20.property
  · exact p21.property
  · exact p22.property
  · exact p23.property
  · exact p24.property

end Short24

namespace Short25
open JointCode

def S : ℕ := 100000000000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (72,35724130860885271538847072517500994259954521133913527653614977685238385896894059876138175529407720420556266787181066369406702088148936483953935951764243107252930079809877997196420584622776584690859435113166241465763800421750661626648895134126713374309559436166375148118572940007263975880267865971818803522704749403938954836841421778233753176539311362263476931631029329528316955290037086865147763967950204938966436488737646187648326729268385423291826028776899621249098878473789978664371634619624825070673830455176313333748195470017570339644117) else
  if u=1 then (62,4281576341061814194602679599448103823766785033255601655222654798175795812785525909375038041455761291187544158372366670897863043017408095613563250909611276802063012312661279410716059048572401109175520722748682624711116646849750360079921774304195441667541372687772481497895055740862685516592671421835323420014215681873148427369722828808739158842704101906549520501180930313388290162584496191349772605831583348111378985969119797470159323295369852595594) else
  if u=2 then (53,4513691890076462336426620519994920590847504162752418369475521743438893292381698657243454593312290752945285249209371365151983351007043254108425619747888933474645231906836062000095298810929508225952222174246799500661931595134554073327667106933312014203304908299525680390060370429428338038609043295390297661443188504933589756291037239091340859030284451627536052609580690) else
  if u=3 then (47,92082034365997372342146020971480189720060893556301545897061477001341902118481879848400819213159785545533856018821503647565127590747626134674515761200103857843130906984396762725892800132444744171444082241914798052482286321574344955839684305202895609640425960594986384995067400543296125978775828262854832636014143) else
  if u=4 then (39,1790992315768978380864870755338387257004224131271172346269177841750198051901765582641124615945863347569303334569786831308481840413715028972538667541755939132805007554868563680160665096521035772018092664478209723803769658581537544147977859727426004) else
  if u=5 then (37,3109222710381827031500734514164779276438613908641553118731885266613247586465912762175402778335445464919866260451706643985922713692969199844402469207177321459893462374357760502263878318762500814171694926470207116151471197235) else
  if u=6 then (33,30930131638537306471215096898160420881724689615535908468978449665564128617873206383199184734767649720985315067900840408083111984827197434510651821856022773521734598542698653790192787018735) else
  if u=7 then (32,243689663590959248819141466044637282990043978392171620815678310430428299278833515615438363439066067106607751707779591674935376481908290564499878482718600186820504205384960551) else
  if u=8 then (32,8283748018066654962332843569071311328659677835690242059107076008790922274227006868373743556111674057635055845171803027276339826859589820104926865406757913632651780) else
  if u=9 then (31,199538673231563480451082517003963430227686452360978532146055913800646375583322388438618164399743160229595938128691540540895760378924376789068296165549) else
  if u=10 then (31,12409632581840056573871427924272303209602686287826784826129961988538505385168299710450637684338659015814848149209370838390674634316493177527) else
  if u=11 then (31,38079923421443867248445586740300758963413638441086512856868052172494467077478320425094897856286474458486481790547790405331734155142) else
  if u=12 then (31,2810487908454669640937596775390153716988945837168750386994114111772109071832034231778592855609125950856145331570576664846) else
  if u=13 then (31,8240476831155430128081510409440434362235742804811319420173918205628361683553489735597791976639559795666833127117) else
  if u=14 then (31,686725974057777423887099729632072586479466058049533232090918592518577808961088089049804713297713283938) else
  if u=15 then (31,1806854431609248543197110581646871007596858021783146419898563870670972283948592728992311686849) else
  if u=16 then (31,106862071466066436340945796701733946585536890257879482743893490116236941248197280875) else
  if u=17 then (31,383416196322647835355518764275361105894348583648566652909003045853038906876) else
  if u=18 then (31,46257047105464594319048228294796156573998022201087329820257381773) else
  if u=19 then (29,4243892137415368295324336294103053418989951907624150) else
  if u=20 then (33,5788240571363092948449727892085254863791381192966) else
  if u=21 then (36,22227341245948716319666291114369138213713378) else
  if u=22 then (37,202133182510690626036879902084582) else
  if u=23 then (39,287470827527184106817274) else
  if u=24 then (39,110675301230) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 25 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 25 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 25 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 25 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 25 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 25 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 25 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 25 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 25 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 25 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 25 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 25 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 25 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 25 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 25 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 25 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 25 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 25 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 25 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 25 S P r=true} := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p20 : {r : ℕ // simple 25 S P r=true} := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p21 : {r : ℕ // simple 25 S P r=true} := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p22 : {r : ℕ // simple 25 S P r=true} := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p23 : {r : ℕ // simple 25 S P r=true} := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p24 : {r : ℕ // simple 25 S P r=true} := ⟨24, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p25 : {r : ℕ // simple 25 S P r=true} := ⟨25, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 26) : simple 25 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property
  · exact p20.property
  · exact p21.property
  · exact p22.property
  · exact p23.property
  · exact p24.property
  · exact p25.property

end Short25

namespace Short26
open JointCode

def S : ℕ := 1000000000000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (75,50987205589370787122161037764966511771946255851000837837342716240514754649540767760477262559841937118909608191634993397161470164103948409473765773219041323672356914693104542555346275817287756620171698598465119962119821848763261363575204112195997548645808454827980716627984221041825797439136943121145109121657721599953632613332788875331580157551780576496400469651942319206684188308510932454839481206264038876255578211202928447237050983006015496477657531001187156549968999013214425622823126019658687134082646670528814337047113048818615292047054486723750777827661264851112911536437457952773) else
  if u=1 then (65,745955807384553147629451410616133080075994523906037539898938861325962663615691243229684103789790448386818280157201506992001011871525575894933753794019838068713486692131965356575881768873258153900961057484676785819264864430510874432282189718718134139043583895043648039696422462687733446825582368309950027412186865564449523479487662657110961609273655468537187557336181950061396574052079051209923430549028573719629084499557874003353958815305754317328121964722350321026406569169678321205597765) else
  if u=2 then (55,11443247922006721965561810054054845948323817969226074357700236197444465311388475662991982787038733250087701459624503959266880566680757044884654068768791074516874027456792075242463560583427625387785083483119130503720005724943866410319623449456271135883136160764452538559797954208482489300502702088722882491790048887840451864047341224761282147325579299397394738196372157243531982253017128460628678701) else
  if u=3 then (50,7647094773952945185412449073805312898136693050254686074288593370404492050190272302070810626568402527564658116229440580486961238268479704070699796488788083308287121888680108340680646900183788062445321676780891064316596286096317953967959069655117937444010302747590178056811697095121672448823408090887121286313901794775836026651712326268976008395028) else
  if u=4 then (43,298154509395543539307651898586446863506347328185357518657004163296721533619411476047919939469554911918155953040715824372449569361501406179976155834242251430462230224980628820345576550754213961349583845622708477248585254959586436005716941656955165074110537003183967197771052155089707430) else
  if u=5 then (40,3789087664882169332165204988410152042618923001795434273361559205650906332109217800636758973838480076897814447924512358164792940461337889619630228585022278486908115309894555831974691780967318273185156788650832629769287424673746572448132399150937957388370) else
  if u=6 then (35,535306726276760096978507621098337094642761117159424699660678324334668159179365315748861630607110333868509258530440517424445928915566873682539808297784009811825249240236276240610685443386606870440922296398982714) else
  if u=7 then (34,282991521287695609868434073595332152549523198196410736858411714714055815727227407240048584573415884984355623487423369398277613529489003710259692646759870142411605239088474570130785333609889838369) else
  if u=8 then (34,2912214095129955023580480837128421623852977384631690017780757651171074434191404791979040493000551528709331790863905808531069004492296527367920167912765855936882394591569220756929740510) else
  if u=9 then (33,6851228062261788431546531454303407395048791572121281397744714211417569061187181027490993547326899416503807278539117236534885078737700969860183110468746842713214753232808) else
  if u=10 then (33,189714064675447952911469172494845419983910689147380614883096052803564658694926801117300646689459020449672228143129395617970313285215722095476216945584077917477) else
  if u=11 then (32,3017214908443491438173470052399746411811771726388722105064538414848637300966834992660646595802645638457297346031446162744499381504504082318356170) else
  if u=12 then (32,35693845099529209135549930639251515976166769027955575248211631176360125047925553591950789599478214556716803453685894623091884963042702) else
  if u=13 then (32,160189074537677011556710918154131301682044518280961756530821238042267282525502538305073193516660093442530270609426669820228539) else
  if u=14 then (32,2346970430768638933330573744361327469814745557898654799003110037757238065038824043542992034108992468647847835709731) else
  if u=15 then (32,8643355071828479361076875406362033579159856479421250329120016785469656459827189429143920433216286172913321) else
  if u=16 then (32,99014469541668774552568693349311089257615974255498436676176316520902557534624257412892154909166) else
  if u=17 then (32,489215023137787148828027692113008193702941600281469929664306568526736984670538628596174) else
  if u=18 then (32,5132905176057642983448887767966203169377852171258648001277545197214690709349) else
  if u=19 then (33,2725938002529719624695336763694635303321058508904335128089808301129039) else
  if u=20 then (33,59820791308453719234514234708787175624709429002191950093349) else
  if u=21 then (36,1168141532769772860562363093435458214538916777482401955) else
  if u=22 then (38,251503479569190608264870618239436802281351300) else
  if u=23 then (40,1108118462400180966370173671727151088) else
  if u=24 then (42,4819037750137743240824696) else
  if u=25 then (42,3466144765260) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 26 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 26 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 26 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 26 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 26 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 26 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 26 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 26 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 26 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 26 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 26 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 26 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 26 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 26 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 26 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 26 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 26 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 26 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 26 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 26 S P r=true} := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p20 : {r : ℕ // simple 26 S P r=true} := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p21 : {r : ℕ // simple 26 S P r=true} := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p22 : {r : ℕ // simple 26 S P r=true} := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p23 : {r : ℕ // simple 26 S P r=true} := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p24 : {r : ℕ // simple 26 S P r=true} := ⟨24, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p25 : {r : ℕ // simple 26 S P r=true} := ⟨25, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p26 : {r : ℕ // simple 26 S P r=true} := ⟨26, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 27) : simple 26 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property
  · exact p20.property
  · exact p21.property
  · exact p22.property
  · exact p23.property
  · exact p24.property
  · exact p25.property
  · exact p26.property

end Short26

namespace Short27
open JointCode

def S : ℕ := 10000000000000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (78,4657369217095177484096654862583832584528836547293725547729225831343046660618123990171381736442017379696006525173152617842306053647717303763807599150268271905875159806069092416285282789312226557751425561209505025797857581311772034668414920952721321664514104162234878171278302335775848697982133705121069445925522986948160865228312728070824284280371829212013141827056605698864964556366702171511836338006056841955068687124485670590316278442044236008652865802821994093004911181499744093112041448264178085053983460898306329360979885344047044978597010930970750311915808838199796667852179106276131358446469404200014855733153571042392698471082) else
  if u=1 then (68,8317685697740289673039253973126072328042867232430548644944961380551465909217116898645624866186545407858554859514260105367851264943737354804194948258714890216371660872338519547177655344661597392523099254045603053536264884993757596325345999359073887461114277452518716954540477939378539154175497653357488219670858712724394237714178980698502434756491141573570695388145743115182815842513849762269184184151393653689707135066253123937856404183652247231873572882742197223246071033317150168837630028120372730084723336941609184084177672030961) else
  if u=2 then (58,15576151058107493068818112733706063173406283553907401468346066808839433244786186884474249117547276661274863657630664569346933648134062956203008455161031627802415561136884481157022641783676593205052504306380419230131395332179437315099913503776784084700268622587058542093864944588009852436076264308250312849030121463505283886763120150371486234009158412691347451563883041092069912181626827088683736099792746804151211798992661087219312553686) else
  if u=3 then (53,40661888977900385360006072907053118784226255839776938195742185929630846453343645121296607866711688755843905717620199691586034997741934327848910664831409535553219387559109770169192354218620448764301228279495881452125907053367533797649242874656936394759646268527254501603918051896327954980653908350490901923173205162573880915592173877774304205301324108490017390656027743434206556898361) else
  if u=4 then (46,1539524578831840302928750252354586006561608994296583672785851909589018716245158716260756541478125792036825221074619056464086728999687114166402634064648731439053413721922053166368497795262238326513575031535231286409406288297036836045793947575393652638301560009808686275736240262801857917499118822219280455357811031037332) else
  if u=5 then (42,73214260763162941692481680073248294803790724667946129777707907879636987470537155288203058911680265989533692572163136627816061481653721377336265305796469298623974635872648644615623700476746604333037682666510248059015305952180979170628101874158663931870799207569543506398423206162) else
  if u=6 then (38,479022614058463466483265821497407666912027024103968368545954767949196772738588174002381580626333644934014296378354666262001314603566922052297713576087018842105279881968439988592011326176245803350743726235384791686381048042546249891101690998) else
  if u=7 then (36,5253078961663292750600558650998272346894316193917670618272931816550877402911596979353965124497197212800748172783736140600726856274772493547252416732480586263141170799016344040127883420494246478076925317852379492196239) else
  if u=8 then (36,15702719622565512153029232392243223510126019722541069582357969230595957549022671374582181439253170255762256958311255573305474716068354930164014289542844087200073700788702550471662772480393011227359409805467) else
  if u=9 then (35,4011574437789776631444337696460184570292036896886418744358914386334171141849810733938365216730637004910928787585145807502343161501902333343559163194445147113598071136836471731909477126369774) else
  if u=10 then (34,61226178777940103334791220662273544357042046522574863391570278893794172922207056313739347030223868685028959302315538633000284748896926628421532793951805882527142774514806642) else
  if u=11 then (34,48869267974410247422935997673604341636216965519064927383464580818399755594195409478987257712055578407976183766715691541890819956735829998763983347780223955354602552) else
  if u=12 then (34,695473111440823648704389057351300018736025887768197781981627334723757187410162287200445326960100936289373676312962660430746553784267705951334955898071818) else
  if u=13 then (33,11899547365524135477823377290318978610742400223234579360659758692175744542351543883412510874653068291407366035914348811588019687504453132209) else
  if u=14 then (34,2430761257395779598003320959607989149497613560109882752126602249025235320178187206627156475599492872612925577084899762293133656669746) else
  if u=15 then (34,500945990740050123371469616717414910635576408742760892155535170629823620377777915737870360087331270335349103276306645143998) else
  if u=16 then (34,8370580302961458303598996540555517118790871622690936701312395476363065457196812793948182499618916892088505181038) else
  if u=17 then (34,1962033608805267145974508470100747442486423552295548713171884348305204059997620366784201686866221624196) else
  if u=18 then (34,23550655195127887890159185128835674795929753302979564128670989525300170491961131202053644441) else
  if u=19 then (34,6945875278758584867430329298824021807945232161036088018456978197701037363619251002) else
  if u=20 then (35,8236232499004019555328030334033481998345776196639498911087885707105922032) else
  if u=21 then (35,1453364235259543581185125960132007804727397655310269141334819771) else
  if u=22 then (38,351840878519439105240631883688646042854963019510779690146) else
  if u=23 then (40,1195234154130153123197471647835942004073926321111) else
  if u=24 then (42,17459247408628184154876675473001352874) else
  if u=25 then (45,958922132755900519749768580) else
  if u=26 then (45,5493405983997) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 27 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 27 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 27 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 27 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 27 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 27 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 27 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 27 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 27 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 27 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 27 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 27 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 27 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 27 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 27 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 27 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 27 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 27 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 27 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 27 S P r=true} := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p20 : {r : ℕ // simple 27 S P r=true} := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p21 : {r : ℕ // simple 27 S P r=true} := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p22 : {r : ℕ // simple 27 S P r=true} := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p23 : {r : ℕ // simple 27 S P r=true} := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p24 : {r : ℕ // simple 27 S P r=true} := ⟨24, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p25 : {r : ℕ // simple 27 S P r=true} := ⟨25, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p26 : {r : ℕ // simple 27 S P r=true} := ⟨26, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p27 : {r : ℕ // simple 27 S P r=true} := ⟨27, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 28) : simple 27 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property
  · exact p20.property
  · exact p21.property
  · exact p22.property
  · exact p23.property
  · exact p24.property
  · exact p25.property
  · exact p26.property
  · exact p27.property

end Short27

namespace Short28
open JointCode

def S : ℕ := 10000000000000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (78,1407603882814360050437378030603871840860498909332028192117308550172917867011586673729649258884303130390095001566050174462757361191220883038264753395890764608081066160674504818284007391865949808355986165464374434654726356073889268711207513128909548188335213471323262165936572098981368100212456270575397050400408811047275130738711767406172062730469996880490641725493963251589138271361379794363242522287148321758839203851602600470061024222125723763612143629677998617515231957504827551440259579306347230770542014767563478083569192649484443543377954272941284678264695134958832581494507599898709009360548757540002876971307680445357596800397067339550792817727173864) else
  if u=1 then (68,2454948284706290408678761020931977579516420591982774373766911438637756768368549223727238977688567064465055349136302189736196400256102606007280547569788502417737983519198688785099982886142855406407952087192073935511767051238891154675566100808665979800056330290821722031391050611207552060081023105544004542758810574570513880416335149039957523357696451044203160395478340178776725878218179367979330348062731580956834332398690061477087479438012094992377799296896910062845410157967705462043895392483535555388081958548294931863758181914932190082628677162240592) else
  if u=2 then (57,66898302185550367134511073685672430088035349457856985835222804347731104896932079978751432639692719270971207259053382136370016548878865338451829219237102719653738396483456960087567755939023487379606402777513949285766828001930097722314229714978927100412963533353122062860608687121186651443309076886798735573759154361634141440947066784514250135720432517707167644575804892828668334758528275596423632956358354253624721111864552802842669083449830664916) else
  if u=3 then (53,366253624693611617720620920799170416732207243041136221354546316330298744757338604443167313601976413033818960528066039173008588644800984091197925707142868469108884266894815851923630372642730328667969196837151180003499536333090291155477581170492238591728655347932912290517446064715845654867179619441178841034914719779924301492854824593155651838524315565885849544727194997665170299281951555948958361115) else
  if u=4 then (44,383668477082790006236273367852863686301896523727663903283795959698268034727212952708236151454730766029246846080032509933638093801143168322402333031004726824918421714021312239047563557511474094193732967031330052704650703335437845152791634821508887857013948690010226294060717760746555058436701159748759465178489296184604) else
  if u=5 then (42,311995212765691049815307718826387766571734362985433646880776648644326616762232506186315780799354720680706062397491238032692350800191549530088382178629163664608148048365314668811720833474490791752231715394857242363742508188101880891124321234483359002939248700525623080572836542490801713267821) else
  if u=6 then (37,52956057435079433663742931748504517453784713098818993906498147527205206819893546902269513137085777646084945396159548029068061927582363295011486649279944865644720727875642812282222936906526173958675394915045037513896039345249939497967256584205395) else
  if u=7 then (33,39802787530330272296729343245841386072595517710358874569500692337025565493624355751808885931152131391692275493069378094034625380642319167424888904970320702612839267625454937028560583628636319336687080844583347) else
  if u=8 then (33,758049054984792592940717944464189357284884493217626304382881249559716945495345006177877203861899032015652441022364627239131569711655401906015219458520645686649478468339679102432649737861258142487841) else
  if u=9 then (33,478799895579449138531635247030747381661058776643046633162014854380526309997852669915118230103576471695935518923822873696640058144394829936577486019461009437000274597587075443602015193058332) else
  if u=10 then (33,10513734006407631009663863918967465167022810914924715326844899563241635661704988389951529325303882873222073106120313540945065478171151700765378419282922551381685265726062554417804) else
  if u=11 then (32,53014543488966713323820837219357330351985048326025409094211845817803236086924730693284860419565066586517337061054942986707643230176480719524550691730594145900090240) else
  if u=12 then (32,2589889517747287849073166034314723048090971001587374265461304453783833390059898249021019815859893158364483824733422601027412521440881571464953854112459707) else
  if u=13 then (32,2585423143079864658289022466474845519855803717482429399079509357719850317508160144617780654093481746779703685328628032576965538079213010739555819) else
  if u=14 then (32,178999127456153406679401968150795708461684247778002989782569188082115972742801817522030723435631203855130647865214459715249521335192603) else
  if u=15 then (31,20353798168614449631083045211448603251981185622012607921993940930058433767644384901072973902537124545455670221637075082154) else
  if u=16 then (32,6909524930593741840831051393383763885150480815462150096225591977767400912122328874530614683643967156619665624526437) else
  if u=17 then (32,7011481308850199933183866062230988984939998210844595576734419379688022753005236147191608910733522642144280) else
  if u=18 then (31,240090259505569056118768656663502300439668703127713285488573999377472871662336780852644541530) else
  if u=19 then (32,454747395496726027152660778627034684132952826840603013383709658827599476479619720288332) else
  if u=20 then (33,4778391643268740750057866108580218992252776242042473057275905667890728023345031) else
  if u=21 then (33,2894159435509797309467250360673887108404174563050619010215665662459562) else
  if u=22 then (35,391932591212771363175796705695526302354158164525242741352760976) else
  if u=23 then (36,1403685242539059441160084568705802254716929394370827261) else
  if u=24 then (38,535382758768071192530301346391783394600391179) else
  if u=25 then (40,1257760015961208758655648294440509527) else
  if u=26 then (45,301308075641661703181421819) else
  if u=27 then (43,7102644877337) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 28 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 28 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 28 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 28 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 28 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 28 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 28 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 28 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 28 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 28 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 28 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 28 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 28 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 28 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 28 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 28 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 28 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 28 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 28 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 28 S P r=true} := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p20 : {r : ℕ // simple 28 S P r=true} := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p21 : {r : ℕ // simple 28 S P r=true} := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p22 : {r : ℕ // simple 28 S P r=true} := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p23 : {r : ℕ // simple 28 S P r=true} := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p24 : {r : ℕ // simple 28 S P r=true} := ⟨24, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p25 : {r : ℕ // simple 28 S P r=true} := ⟨25, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p26 : {r : ℕ // simple 28 S P r=true} := ⟨26, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p27 : {r : ℕ // simple 28 S P r=true} := ⟨27, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p28 : {r : ℕ // simple 28 S P r=true} := ⟨28, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 29) : simple 28 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property
  · exact p20.property
  · exact p21.property
  · exact p22.property
  · exact p23.property
  · exact p24.property
  · exact p25.property
  · exact p26.property
  · exact p27.property
  · exact p28.property

end Short28

namespace Short29
open JointCode

def S : ℕ := 100000000000000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (82,35342696645162719217130257660826227449846006627105746265458555628911308011095635922335755275467580532767683441219450129570027795532334971406359673364250820108572472157563826047670576550926644214822715655932597375452605081864259595645819909537584113827031451641191478075582519467372327130488110179347350620590699401548671149278996558592879217373683457440990890925494019584900243516293402324360697483611731356723758280850559269754318021752488650508170817514290479541962833058299391871194689869802274031438055767080754825732842558558955684666449378250770739663507123806187111826831513419120132738946339219649978139953646011914668749742205716171767365393556698181261528094300089683377730964101096914151107964306878283425) else
  if u=1 then (71,14015275759121491176750997596381894908587927967594894096886201410399711415587687874167286991135210709021469593972723470289116422210020414190877962072759809983691819817223125071738378672746949327321021905505285060238592599428724660787661734292683460072401750119433790317064666508934849295511604240399201094461901216104168766503653850481806814479097954120153570242952847589228478980254025492347678356752448324702829058656547154026927612349952859531600932217345506346651028065098390674129719098788244293232923135525902977669855492938692582288369340234677417591729595653187141787334372990728126555561709) else
  if u=2 then (60,23310039929691262745524304082244349006654578044951455830993027563126002766197715388692450549366891922965428977264504221059245181244064526271589011031013928678360993672564559646714078360777043943510139340326617367586637604860963534139441074365055667410670158903872562450551841787956782417323997089846377572410709360101674915517574530649714000905139250823496649307215988799458874589046477054571172614503444802558722530139096966348032748628622323969457880771015090330233382948584711527619733) else
  if u=3 then (56,996938887120125287815508149826875101304935112499316557900390561686203437618278060498676857153544113702452148184688925207138653655893537164797741650399558041676287319117863766859266508311773333676411123617096343204095586453636431299860098746666601279271227255002727400493930320073348776043460945343032640655684182028171131634801034429567006978640729679294373189261090081055631112155442507882365669481543186146156068512023553496004312762485) else
  if u=4 then (48,8567381892592923810951715214681174283152140139940021742147169365739761979171823229082683308377324013199641539774594292286446132961309223680298811127907682737853614297918393640971735986179036485840199774047190528106100322307632721903232138060260877318102563286138943397022626556493687688637849548788437542808166063241761329532462424130623405363245404894156491341) else
  if u=5 then (45,6481041910589768754147015294531437651998526823930210622986124681999576912639014005790225758996967047376963580712072540692864759703709727699715105615793648501977200298418457036494397751496203522974545250595465799913408585452553580841312802883185333419564269804844210396773599628581860665370294285839516138322287095131198563791) else
  if u=6 then (40,4333913974726661858686154347477577731635258120571503495196420409489480018029327504881665351859532022878992787380734910267444613569325759935353246621426394903413905188517411691809367828144327991712486790937246557500726685703999118895910714241396373000756040550702887696054137130) else
  if u=7 then (35,4164612294580255858237818632813257646214915489526925292517357138883175571068335391099916854642265001618297995569116574712823832106828284789241080630174420582099445240521560394471346877710845538870934939827554325962935125311965501394) else
  if u=8 then (35,32060925725790624573938756330991943693269728327389984766176751041590026689142851704425602965841331636325497974473442195261853698053443218744536714642047928568389254857635376571192029442657438567462943976316358961414924740) else
  if u=9 then (35,4215442630337774916798749651134752232437928954952922904102748669862008994571006097391502795059379269167801499337976308488854642571535272343434828690774610444624278710887749001316103650982446647167431679549508592) else
  if u=10 then (34,7504670546188513895963113510264666420593985769635584522386375458055953122281669917335763478251006229770033175406975277608127851892799332229616957983930266461562252727312182201511029250132861156) else
  if u=11 then (34,13892511241032768607251241433959184238125822829982954075839966238097141958930332429427543868187910132949860275139260801221180661256385142155249590579628370295105379344117878098734350254) else
  if u=12 then (33,276002874286001651146468037073583897835237249295071037279674032670556081149145186415987289265655216365701951321403087038739531873505777346580479420587628996287880908699) else
  if u=13 then (33,773809986466392437988951029117329410090518761109973872185786932501809591001297899812851476174925648210383510030381542819702911003452602029814560596077500793643) else
  if u=14 then (33,15547615473575408847036673328513855243930292234538256910023605185445637303691556141801585388897667234124001609111184945372069482006509154638262921811) else
  if u=15 then (33,10042876004568810106294310144656147378739955297610308429323756904999354724161637292154209205715729093792774711424940517272433057555462242630) else
  if u=16 then (33,202895313258351958408915707384472436877691822081000116844543414070764478164066488910514126506065529960019018536846618660584805095) else
  if u=17 then (33,139672094164051458180130525527570637465646210841589771288743595905534085175260856864165670934402311081503891785819104881) else
  if u=18 then (33,3008398395258264376886395049421350792539224061560326875013927671113961308999306742259875705701702085724069037) else
  if u=19 then (33,1752773995892979255295586067987779467264062048854090553029705889162245027591223860201909811375254370) else
  if u=20 then (33,36647986150383704177191104324267666814662946169116506499035597094755749665816248886222687) else
  if u=21 then (34,6523998044954120431056707571632783820002471903757045670376633644013784021193488664) else
  if u=22 then (35,6315351073947344389471913840629790226579671715361409980682264277084478772) else
  if u=23 then (37,5239566279635462363421470343949005180032359383978276504504132037598) else
  if u=24 then (38,147167876056555874162774395562720092496736710280519926577) else
  if u=25 then (41,17810540571174043681608525552245425167111929724413) else
  if u=26 then (41,132811977228135889831313742212725952) else
  if u=27 then (47,15248524738325195386118017327) else
  if u=28 then (49,6767967950099) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 29 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 29 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 29 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 29 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 29 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 29 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 29 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 29 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 29 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 29 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 29 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 29 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 29 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 29 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 29 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 29 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 29 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 29 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 29 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 29 S P r=true} := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p20 : {r : ℕ // simple 29 S P r=true} := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p21 : {r : ℕ // simple 29 S P r=true} := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p22 : {r : ℕ // simple 29 S P r=true} := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p23 : {r : ℕ // simple 29 S P r=true} := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p24 : {r : ℕ // simple 29 S P r=true} := ⟨24, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p25 : {r : ℕ // simple 29 S P r=true} := ⟨25, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p26 : {r : ℕ // simple 29 S P r=true} := ⟨26, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p27 : {r : ℕ // simple 29 S P r=true} := ⟨27, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p28 : {r : ℕ // simple 29 S P r=true} := ⟨28, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p29 : {r : ℕ // simple 29 S P r=true} := ⟨29, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 30) : simple 29 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property
  · exact p20.property
  · exact p21.property
  · exact p22.property
  · exact p23.property
  · exact p24.property
  · exact p25.property
  · exact p26.property
  · exact p27.property
  · exact p28.property
  · exact p29.property

end Short29

namespace Short30
open JointCode

def S : ℕ := 10000000000000000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (88,261913898763047514937887211992792295541480058074438247084856600000155839062326206475586173696677689493504924677305656884368950665229909831701606763460296232860100987512919279037172978978350092255601617439583000994230876039968077675494067224691493203866191305625618874843036902244225753890868148196822798974968623914664658324290166854300134975174615142914974990968587503829690760331795508626829881806551275618347801614318421972300271227228850371991494406748955477329217476387221218198860587067785049874580890228636229413367484444357841437234189635852448805869164753874837249120054690187799764327902324200417013552538655895254324806833282843151547995147156430076611658449834524783124970759778047120227184211124071906900920750529908631108214745746783384262448452987933702537037267873007984970326240) else
  if u=1 then (78,425422213266578947329181009272845626265010755316988022337688395723568928915132757083133827098200622576810446189713335177074490602264467673100267829559633112396311769489912341685254473070939591177412341652381331734257551093095137485442941597567092525125135187914559784261778701888654310036688051460936003581530874518738276721947417375407498870213776894718971787875702762727823502804391297330233547711578437451794594012674337998014587412752565544172025710307962261039330425544119378347662089144515451885605099214899968833008071106488281041895268839275045696005009855067153253545692355849190526153569317955753658146426546305312180108184738262570376527682106998684971496967387279582163) else
  if u=2 then (67,2699183913731580050234924524214226146666971398892509765954269534999588462505620420361586035482048456378941601351950793129404869543746287339731718022454036218936986450196778914039701008220889353090692538767011077432041985935372318988561754366206704348476648165906018909068069504023383754299367822517911792816622370350837694293251738919706545848270877766198503389273231579041386006936796499287006616113279972656643003481204809863012842406781193523826284861052847091448662852415542556045537654287484496232785258251662691832062035998991944561041655078317548763623331541) else
  if u=3 then (62,419986741443721354324805756596376863744850650773480983419365068462839450522058066018637633061847454645703057398925113451818096710770093266256902679808244701214215491435775999528130150914842629942585034276658350310794910999140154834420268096540948878780831146911941311017518013879535956494343018915988445277246142715477406856798693359452272739832530897263954802529988268979749934277314166146207257658360615963223120722467907852578595971177739385152493648424883141653170701182709001193729585221337491481616) else
  if u=4 then (52,49152388876318309613758088709213047742742165431151093734675685812396013707921002728403410408846307864985666862003779499663933470134135087466605573452073714192663940180117402119874030992035908797347888613657394127910145821900430113736001650534253738848676928635444889610066938093186611138652641562748507419348898691814649017016723165370992600919632601857677043690652358281875900610457609058503102919009945851) else
  if u=5 then (51,328251682279862962632084485093490688603484461361533602458263269243265219420341964621566018184431856652893483956270013200255391600121281058468382492166892529824563719441847155472596693864632594416022543768355772119363213910319709652970900618434659459813797535680164036268771619537611730939127471537607916177128630780453600738611103867618039173424933528758540037193528311232616002451753) else
  if u=6 then (46,112287270248270406122260842716789189958165149950341342247425700446000368331746434508516883724981972151047226559407424755181825425228517229504226074393844502370619326288570336264025348147661313478819432399044592628195996560243564979212397024148212783859798683394871692605962096608041113286812481591686466255365875881418899249248378132) else
  if u=7 then (40,4956580323028424367328717213140697783192147054304950055754155241343571239905811621908137819528787516171361089826625078198824751432935245788554806786418185899461950345094635660643917010871751566079644570952291607959270060932577595043695299007500848414357225842964196788089102408) else
  if u=8 then (40,1593657031123214830686952720615169962083577978921398631448160560840249959159390624960799922292344803435527359186449597215530446538413101299113500869752159041295254544197772799925139316616159944702301290213485416116691760610000195743198676951656190074345814951744154) else
  if u=9 then (40,5650704437240217431901584171119251936451018923836667481119291384499378525808535592542417460079224506180883378684654361774656239263023924614889176293644629890495366661456778496735051802683307765304705687952956063615062012926799502207644789399128736683015) else
  if u=10 then (39,262256962439098512236152176269081912002116528908304445407191628419240690142911198785178912249484409170185725713633353381867480191899642809029350180196006963335019493045747780738870217232468535206362440179858642741729244233696742996125) else
  if u=11 then (39,9272381862475374550009303240113460332746538162420950778641290505499356117640749714505785523023274192312858674868910945572844473371331872721594501595902919385063114174199856163104396817200432868920813044326981613519348871161) else
  if u=12 then (38,5076942139511022665317466819270179093695046762664981158062224802821763660010097700558619586280994360247955216090975770248322998336924763714719296062631451561368173389274496976716074453383270837030816693967) else
  if u=13 then (38,239779935162412501538305316185787448447273571901770963278217060322933967257779403428473363398378132993718898923175803517202326390729020043337020973726676857207107922570773560136913509908048791772) else
  if u=14 then (38,234997937046998278781644320610682117867792407231405714890438235215618059394661634851827622701373344642339648466293995873735453856302569217699779606485425583093925119116506630205537533) else
  if u=15 then (38,2965554624340318897870332597614840323065660692064311789954451483051198220491971586517000525133190839114230121552832269613549718823519015015758404162398723206446504969257907) else
  if u=16 then (38,3113639981734082761755462932579865961759673783370125710540367272613215524486712217306972317445866668488820117544504486448062338544422649738060790220284136946750) else
  if u=17 then (38,40523181795730306504707205610836376824621715780721072262948554568346475999914380637810949422377442516168096939915637099534785718157700672153845075848) else
  if u=18 then (38,40105963087010648875508098242192223125180697729359955288277609719401962104742889304072362326558022299358640029750829160019457737291022404) else
  if u=19 then (38,510419844044604716216060479564984471831133478134617747568660631818428144186112893920082356004621119845670545701813850212617207) else
  if u=20 then (37,80144883704214271368770737904810571164694512137085213146177035002326643829194880713348224802921757919902958907) else
  if u=21 then (38,7394470018981205131868720306520911595785999120625078124968629350292555539173257082698302104074555675686) else
  if u=22 then (39,734477814225736815835198134659738445265063953924167797353230986001307445943119410858034769924) else
  if u=23 then (41,196410417746496172029865578010686440400574436076950141361018747041394936908067348148308) else
  if u=24 then (42,816963570870998848563220817139281159271020704256146399969936207486172303230) else
  if u=25 then (45,13092799649790110069908523027498552038557046759090163696403094046438) else
  if u=26 then (46,422225971322419694992684060910226907561402201822446388) else
  if u=27 then (49,34221841199192392197512114075528759512124493) else
  if u=28 then (50,964996144660025119039976554540) else
  if u=29 then (56,55382246358048845) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 30 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 30 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 30 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 30 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 30 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 30 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 30 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 30 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 30 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 30 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 30 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 30 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 30 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 30 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 30 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 30 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 30 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 30 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 30 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 30 S P r=true} := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p20 : {r : ℕ // simple 30 S P r=true} := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p21 : {r : ℕ // simple 30 S P r=true} := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p22 : {r : ℕ // simple 30 S P r=true} := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p23 : {r : ℕ // simple 30 S P r=true} := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p24 : {r : ℕ // simple 30 S P r=true} := ⟨24, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p25 : {r : ℕ // simple 30 S P r=true} := ⟨25, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p26 : {r : ℕ // simple 30 S P r=true} := ⟨26, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p27 : {r : ℕ // simple 30 S P r=true} := ⟨27, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p28 : {r : ℕ // simple 30 S P r=true} := ⟨28, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p29 : {r : ℕ // simple 30 S P r=true} := ⟨29, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p30 : {r : ℕ // simple 30 S P r=true} := ⟨30, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 31) : simple 30 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property
  · exact p20.property
  · exact p21.property
  · exact p22.property
  · exact p23.property
  · exact p24.property
  · exact p25.property
  · exact p26.property
  · exact p27.property
  · exact p28.property
  · exact p29.property
  · exact p30.property

end Short30

namespace Short31
open JointCode

def S : ℕ := 100000000000000000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (92,1723922094141598939902554385024062009889778351740828231677383939831371835890154751197098303133499024880790722579625972348765649318786210654273181079108929085839861095076766150110020628693835122220821940539863326073288773673061028636591414171983297958933575123663864030903320487314219869106533299248624361599466323932726251439742447108833531131102328532710253685425041204869332762811309418874553049114935686581202741023615013133976888267001036277199017587951130332274610569945036962161749949029934091210649762364653114818808146895884079777789502891715083506894528283362892828861507173015359329245669780961174940542229599461089569670823255230130512540733551968113004601563638995145398419584208634540973437880758069923208738232564214280101015924703520195207676119934087931966608743041050462946325305799299612259156019735550679914793413827737576848839333034317584) else
  if u=1 then (81,159169348347611577164649026487409005528989937639947035789792389560274464422979506195103002702900614612682007881461587488557611310047568935333709460272264663615616074129575012340811409784130768545800902038990105166441711515384167850987051604790131908829855943788845413503922156946625024533580764066900762992958738995990639324771417484258479808343855606824338161034523438284626465531653682647566248180603306140876154697894043280413340183274011428963675824493072251742520981047151622827724486093522922581512298274230673092709593836474034325057807329043985582341073375426191653339523800659311156609887493966868022591459244530205492757077637663485073465553362114391282060327914372801436548274014754010933605081615164341901119502562981855) else
  if u=2 then (71,33092111766698619388482832453401734474109227717425646607790948012117362889611730654229966198337062304615035043554896107373631802229063766574379386200889805479835775449175224940858087781838779486412080481815094491554044912052033404490844015205870647418647149888773828784599037802434549212032843157842176128394853789664087833428301691432493372881265185477025382753207389481472332078403047829484186020772323933503075902030305359769630098448790409326310323344259240355724890071159912896644208136884620038019919703329755082900773109818128959970944512922476620569291430696353176479013064431739959367225149102860584605183811284) else
  if u=3 then (65,37462204728218767938036395113116964500797122886975493657587330596206449606178108878756305444578281084259583246231048991093265255333915367812245496473550236520275875402606564576484332734956799988767486343284171021079831785402669024416106099701230363169497382442749415500252818553492414687222181259938275273500832861636164204120739331096208908779121458621066678378876591968698570715877224895281434089587375875039793922143649135275214273875527197206289556279400196333143059017545421434796641153301577818913042848924178510742788718227361354661552188332) else
  if u=4 then (58,1293651066077570240644376763733510980402085235153471258338405131204689923828624248482088857780156564499473200027245537001833082302684056764702949949266441482420006390519002658982263485697194945859999907691637579690041043900461656486898178150281106038158514226678979104932590685119480578572479769029061549690758712299982312715275636515561873782578372034074438675544503638217280898302595012956830426585922708266179977638190915154664970433553761637272609809169474017047356056) else
  if u=5 then (54,222403668136971874927016985802031651124267028605695112562801925173361036772060390102424536749267648528528005506129076396094988634702759899148317290858796259791091612894652732855428697069156697575625681921119155761377264277879047134920054419843508974171747899688741939325533163128261727636584141829061472952291773454309397910637274754787876041405756937458928906378715583942766974520962471294005057151245889946464141798372653) else
  if u=6 then (48,8682250413832168058310912824755235727804380556453657883738813991293738387501429192532402660209943910527464932243970484680478377361462751607805976135825788765165170589297979424231663788035610413043559166392821016245830451537216328628344998695061668805664186487432433562387066103471742551528702243263572495822755028399211417246734609184780418868342637612033705588) else
  if u=7 then (42,1022958045488984413761684152119468143647165461505294936323236114402349609177141769637078262403436139009599153229445260408900281524762266397083282047759533938448219040184638363997469265884639439643626705629990969294114532044888521102902805413230335484644555569271534622923199134510617375937841028092128902) else
  if u=8 then (40,1284095542295467584605554330930508774955096094929803611477726460193355655336382520989652015396270186838785361415816170118240066530101041736427393048427759143388832603388220296756005218147623743990435333744885529739331006123308359472159703880447541514040466194384563760165672007) else
  if u=9 then (41,29063231925662397672489019555992333895291658881427383697991862292264134730817293338080142269195075860135265120256569144885464023803246690601331766109111048158016912413427048456497303267552812417470690897908908592181088122635519964029961399827957489121717155580716065451659) else
  if u=10 then (41,2393271321872090923254738672875241372390211128951441820098265696408827210648280347944360220140699159505179988463359206881081424221808109580496410681884156243963516121217155889826038807077115621365648688296860512070901739956904645413504867013662217044561835125) else
  if u=11 then (40,6498669782513128393271439812301011424663769299651469933634649944299526823784260000446086524731936254909221807013516047407493814128864102221766320665236582228629444879609962375906624634111443501803539904560918143526177826089871334874935764694) else
  if u=12 then (40,1366763667733859758628143758231678565979303265906984804745086327103760542720789062548384505923892082792297823521677973327985298111604287989454874659581217656945411851100978127495435765514657605772255522227973881223449870673641081) else
  if u=13 then (39,20643233176509718577522470326565268621203239149508196396919062943853019752119194231588781694338480287804901803584563329317473038665766777829593050328617879209617057596503892338877677236467138961280268463705172314) else
  if u=14 then (39,4292048969862312464822673845327531863061125213821328441636536028082779808095978706939521967039800486746139503943740598128365403009928491882666235784843845321822486323699881210211838555793164971171297) else
  if u=15 then (39,59261309285080574686577047775188620717517344620720041865214131465998453878134018837663101885204434702813339789850109590723727586882536518882981452014757864099199082095732876452617604887232) else
  if u=16 then (39,24797128508062270622351458871755227485460757822700283858179302257520837819755343712963413159396917727577352404231972887238171345415704630989961378586637055857916738025882142625) else
  if u=17 then (39,210146892080913648172111266059275844872184788335652860785537352724562882538109750501016212785101921503331607188288605074701145091387455244979705868529448662101059439) else
  if u=18 then (39,62416471458475714032054390689940947288273641272935649561313850008561874557713229427756006535507086309923846248161595852237592032190521901525194172313956) else
  if u=19 then (39,639059633676913915745842787971847992555226523042731818908025385648461497230458951890665343567255069498044453213099721155273187152492503557667) else
  if u=20 then (39,254866723464106559941823326299773708637086760786117265939726535481962141445517250607971041626536733231891890345371273661144328810) else
  if u=21 then (39,1992453471335968547415296289103947524382864770767129583570726981199325338761944199188002290533839915535966050743283897) else
  if u=22 then (40,489560231795575040766751749634085646682448638202409898681358550305412578761779616751518152861603836536465827) else
  if u=23 then (41,506602438912902357159986864045187585833843270227110284631465600253508218817570388942631312558504572) else
  if u=24 then (42,1337074758534797793236926992136204167947492251605550511284747403569678288810799920420894) else
  if u=25 then (44,24483699067539355682010382002841474757233066958693441681465069102119282690455269) else
  if u=26 then (45,42495243847139291599567868376684485705482268542688255581491166328517) else
  if u=27 then (49,77632470129698238321460254562583253682544768461996590343257) else
  if u=28 then (50,81068867567672588018753897208220626856375162) else
  if u=29 then (52,2742337501465324686760568100693) else
  if u=30 then (59,106696313913941895) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 31 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 31 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 31 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 31 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 31 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 31 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 31 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 31 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 31 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 31 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 31 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 31 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 31 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 31 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 31 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 31 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 31 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 31 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 31 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 31 S P r=true} := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p20 : {r : ℕ // simple 31 S P r=true} := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p21 : {r : ℕ // simple 31 S P r=true} := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p22 : {r : ℕ // simple 31 S P r=true} := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p23 : {r : ℕ // simple 31 S P r=true} := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p24 : {r : ℕ // simple 31 S P r=true} := ⟨24, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p25 : {r : ℕ // simple 31 S P r=true} := ⟨25, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p26 : {r : ℕ // simple 31 S P r=true} := ⟨26, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p27 : {r : ℕ // simple 31 S P r=true} := ⟨27, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p28 : {r : ℕ // simple 31 S P r=true} := ⟨28, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p29 : {r : ℕ // simple 31 S P r=true} := ⟨29, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p30 : {r : ℕ // simple 31 S P r=true} := ⟨30, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p31 : {r : ℕ // simple 31 S P r=true} := ⟨31, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 32) : simple 31 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property
  · exact p20.property
  · exact p21.property
  · exact p22.property
  · exact p23.property
  · exact p24.property
  · exact p25.property
  · exact p26.property
  · exact p27.property
  · exact p28.property
  · exact p29.property
  · exact p30.property
  · exact p31.property

end Short31

namespace Short32
open JointCode

def S : ℕ := 1000000000000000000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (95,676327151351476891990593425223283352269920372007399908335416173850016309556634255250036632828017344683516793349067326615221298997360153252084069943712286098931727318002043285308999161794476872685634690119713727124112691624739945291000928106795982417373100030113333092096212740444645719530184664481642126435599879838458916280465578589816325483478534107591521738527690851751791195457920445192332357177880678087721493411886285058997082919544347343831616731232313777669221041619540458221033195709833889307246809713405362483647016540692251609347006209840102545079582007273016433912549472408006944269207192149595631086107561103057064369969976730188191429559227887661569168630982232943792070479398186797303696265467936655978903449408975707763387114152680476290349251838359820729198302843286595554414847022478853648547278493722019499473570610261745354916289363995796256180009549332387362025111689790056803243268534297257384) else
  if u=1 then (84,3811348965391683361881678800221464862799970692083430471193360298145457633654469980878955897333154084704657786230249498732757682820509492881041655471375929258242781934562087341285381895433268341299835382843900024579619192020843463304540471831035846989950372006227063625848322747576280407495835095576855506050326757771285554627965028216644932384760398245989723021011302087760398722060813433424941413240343694752708012280824673080927579356434248752119968733333701039389303827161967074800300713092260475127331558699996996355529729488926907392546925601809559145929159251646662728763799289932165810759234992720808007423798611345141744626565758276414663958936936069648088827436152734355882799678040338686214253983905786661292077628445504667214916831263506118230270790816542312472875840095467) else
  if u=2 then (75,103862751577571242397593768380563538667169756646527623129993089510330200412998941370261442829519102227039306598777301091571989807679438900227066040830536512983993630712234960726017560666253990878174858410872299192191649940431354465737348028208463073566856050759942064656381543231519191865749106903496776717483100584688131271420501199564005341689752539969714936155296931940691699102185147281490037990690481154690660961025199316724028203820016752287896953497704751380981495928564589787813083159211870234005958707090101790802725389781624466410986542612060221990503341569165136376368580302436438416725157893627635927960108935430063168855274899968520919489612783968241762338166021045) else
  if u=3 then (68,213859564159221964751117523496468400564082208445554149901438078154917502814813020596455605970130759761494625044353915117352402025058464243117629073990102291508621718615155865778447721666664754414145175506196606167248040909119532379008761173100328117292249363247384153862090038682888397490150920899550667265957363396943016105301265710867338107243674937360346694824341493557220091213747601935038584971579277536170093622130145670684811771114674534599585984527518963713721129738048210558814057346641920994063454434196020098364383372721933294223528676269742033785507700664824687439933967173651657806) else
  if u=4 then (62,1936258710626283266032261801002746486164895348406794857864076626139796010206900176877671889422997518870094947037144314246828423462972954133688407362372887119616716702337071426995288827240651012112185223004220416098632291822312609445439672461490013239730143165128741660504512340078002460180797807141572755164313744665093272259391367601024221064143738426112698639078048818162382732996445102609496212071118194646177165046849233162905659307312767650252195650550658928229931990653139436960818381409462446879490494890902571178154) else
  if u=5 then (57,9650447620924969380174892794777129930085958694385219542451500717039474808081013694556370107997391608960064183777178469901671077915381248961676245363012931760293792830537140547032566866338166325804040779406538561274388400864080767463580319610164886137772649744544964516344003183334569707549165862023940332542564117509028043111344998810724523764058524260835250252427802270880135434794718646025238621809145723531266636741835780397990758910686090668701867660547242149) else
  if u=6 then (51,716405923177682319504658019659439516080293617823974708047838328265562404672438756381228324914593408284913887421821574266488805570609618717893888198940068036297497325396777993861900126264975925029269840876627110922289956024963497648686256826057211082333604458062211641967685044401393469471407400307736252196089638096145747743679619987799980344291696859502151881379183685240328222404863590600615796739) else
  if u=7 then (43,299065218497741418242877879452456089153557703078808318390859406301666774854617439370594092527745537915859345125818405684243136882481012860085441140693687564609601771503461583164386920146122917347586210081232117185437559718468179267662139138535023585363571502336694378074985763046841750606604058684876400717793721997418733257) else
  if u=8 then (42,2137733574016675437285369510858004629510921021491323116823491317036922248175393988101385140237633609300997471605741280164484513782509483281924847605547536820761006170899449348199662047649952284183372919782453123771562006373852952781057524064692093112584942565871251382530772476427124212191800000677978515) else
  if u=9 then (41,67026264038028643921575878268418807158266033156881316811479626598353318341794137488491701995454178181811525649093059275293345027033188030590349764452199374632052320337770332654698824952770784811130557607470887304673327222509339489173731914076157339363710906265982470360322188331216351) else
  if u=10 then (42,21380720877956747136471377207902209590771606069243124797263354488483639289190874362832945550304425270782892456122489165517614512999086217499409062981419453876396972866594935238601807844075709064263646606068623586890933121353837300589205641517130209016830788921191149237117996057) else
  if u=11 then (42,24335058938937286666136764582776550051079224056884549976185668758940054684914683671365363928292536496929034988081853026368097860949580546336077861997120841880246407785450977528542717576603102256497390536149525802380353080030888979204749586461004388857626507320000822) else
  if u=12 then (42,1809007830108685018120896432832241896186741688890338198849365671683985238860275668091466759794740342131989926728558879056207578170396501557346450695580244759521823562761336404474868939117777384844979395260590308870782138669532087337313786780959209140172) else
  if u=13 then (41,2803320692395974366923265417422000037340425854363359501712160283046577419314024979831386309362631728329403116109015280410908787817884785437714323277724274614499701245590468858682621174838227933839757240241950480422378768111422088234098) else
  if u=14 then (40,105782841410995920404186364115569080128492738719113745241681671520978144364465350155999546169653016714907345342161733169937299019673517165947191664977534453499995317745021996434996319743262750839812526062521874386545) else
  if u=15 then (40,4505923014071985025973719525865229076629945090188193015863919452212422290032044119893168655874701953037384084100189844583152396246684122599132127096116733489101670133898499032709616927200650132172325916531) else
  if u=16 then (40,329626072185174581266136065905428449320786859582185961931552281596891000788706225131001342545404520788684764952783087589895238034273876364054355355330090244981039191586035756188241075857674222) else
  if u=17 then (40,4119245312392119855011832755201481688347048543169523318809283060754637907804558127812091360701887770554367599179827804320681110676093781597394976783263162551767713508574768499853878) else
  if u=18 then (41,14865914277105293465498949877268991444536223357930758819093819031809266048617106828054500056790236705738359243971743245403174579049845120885923478592139137176416671991999401) else
  if u=19 then (40,3035511389530956082426569605514216930951745504246038892457297502567475828906341814822488457222749523107614827601819672389228369670994039506636946337170080207) else
  if u=20 then (40,473936915193762700421347046236422451894644929365543993257899372203144034535741409433161082547585730592880334499428725504283714230732923247943716) else
  if u=21 then (41,4899383141866891645514824208192129716001480883533190404961472752201484997550432554124778126561547547876872703125672740202024459927879364) else
  if u=22 then (41,248070204949132272623078498623584828016111568660528671395440743120493976389509803270162972525624200532407574283262731301866) else
  if u=23 then (42,539389760322827732086149407537747566534314154600321054837291437085023173652174779949108636416267770752546682794058) else
  if u=24 then (43,3717564726472982238771140514998625151086141604591772557402831815139802880652536632538275998913354502116) else
  if u=25 then (43,3286493128050769069156344520721419255350407948230669257495562321486275049600140288959992868) else
  if u=26 then (40,278993703954521874314828937389301153804971941347341900520763217885150519) else
  if u=27 then (45,53319322143491077483654754012153432926391487093601178650313717804379) else
  if u=28 then (46,860542734202298053603055771830815235220668743245753754) else
  if u=29 then (47,292066585398090745341057243630770437105665) else
  if u=30 then (52,816167265115481854739506667222) else
  if u=31 then (58,240639509951875595) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 32 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 32 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 32 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 32 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 32 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 32 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 32 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 32 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 32 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 32 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 32 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 32 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 32 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 32 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 32 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 32 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 32 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 32 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 32 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 32 S P r=true} := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p20 : {r : ℕ // simple 32 S P r=true} := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p21 : {r : ℕ // simple 32 S P r=true} := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p22 : {r : ℕ // simple 32 S P r=true} := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p23 : {r : ℕ // simple 32 S P r=true} := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p24 : {r : ℕ // simple 32 S P r=true} := ⟨24, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p25 : {r : ℕ // simple 32 S P r=true} := ⟨25, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p26 : {r : ℕ // simple 32 S P r=true} := ⟨26, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p27 : {r : ℕ // simple 32 S P r=true} := ⟨27, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p28 : {r : ℕ // simple 32 S P r=true} := ⟨28, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p29 : {r : ℕ // simple 32 S P r=true} := ⟨29, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p30 : {r : ℕ // simple 32 S P r=true} := ⟨30, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p31 : {r : ℕ // simple 32 S P r=true} := ⟨31, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p32 : {r : ℕ // simple 32 S P r=true} := ⟨32, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 33) : simple 32 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property
  · exact p20.property
  · exact p21.property
  · exact p22.property
  · exact p23.property
  · exact p24.property
  · exact p25.property
  · exact p26.property
  · exact p27.property
  · exact p28.property
  · exact p29.property
  · exact p30.property
  · exact p31.property
  · exact p32.property

end Short32

namespace Short33
open JointCode

def S : ℕ := 100000000000000000000000000000000

def P (u : ℕ) : ℕ × ℕ :=
  if u=0 then (102,92456065760977663219044329073102680390016016569294271906519270493683565890856088857014150587864479499707733244886759767008966843629174216786048900211465870855065362981435311236808061758098399116364675630501529457633838123388344840395868927316853288109096227349053628200295211471211467668109108954719341800152051802034008955674492857314228666112953311892206462671388189216585965802720542422884356826377758568654089002052785276285997498387521874520946336785677212183883197222988784894514720008082172500960357310491609738566439409183817259589949503006907211252153165594294233130376737428325424497596047027125121367022144077673854626897065270721595241019818986780433789405911675731617607611196681117884872254545134387251186682944971895380183653192893304378469614778643091831765567081013059556157474776849705286567506417122618384386446688100733789575929308823166810079862291366369895739702939375846735769083351288913956530458508405035417435035573680042233781683600050493309514959908628333891116814367361357375837296762) else
  if u=1 then (91,1987546822638512419928258942028028609337032315304257865129064029141527364286288683087768373817674698386663384935914485443334084689919421376517132438281923618588927475164757171598864972351785364849130470556210282770157383655778153490063193200799464865346155933107681188941618464468513954119126006461065215719578977264750923126884673365160211485384811890498323375479567650758159644837309765539046629453711682507297958959303552276087207702551236245193580876947892561530602868805135879761979302565420684638266354682943687046586337147447504109373509813317176038879204608921791795030128635434808681974080975889805466046469805682333748619977717113683617259628105587102767856526696642846371880412199502473403820348077730123887065428595872512381462743400989115355187076801831025665361521232519240082653885828982338685263045473427639810749591614771527371705937663188965511405349648844974) else
  if u=2 then (81,384848108510149755191692935857020603896151587010237243754419061648520483628647149693774923773078302907448088127276875070898809466227906273541146404905009544343847755075364146771694249566806058151861222777058267532539451791789824133657841665002717267082755820360023218541658126630754141562065599929926119060574775451047958115763425358387581616484065792958597797190241431378680030974416744564013724863715323018224571320485477194075798425985525082950721390451472430600397905990490207796980712377136188883956413357662730539425029108928939008660948463985836868053603874182609405897387112122012457214619742858128118181261516581894950870508533793530722171689701357453222306975755521386820724874246307482069497617779347951825175168432218560027581267980467307121036) else
  if u=3 then (75,103864998377849841894424473143773948631541903885055374431511112485451992225198214265653568232767957317142128920512934277440231919490712438427457858826110209019124133108789462823287476659256206677937452936270029831543587096466719629059790956735826281927730598956164159556762977039118147201797532775938227336676343369651455362026376492216118376986178792165854422078085358750584849161241993399682297840711717122749202621581004940386146719304246493527266170823723442875723001682344314678125092520944909668809200828286158061188609196511642413572050867148024488124108277338368100345960444640176896262468368617759259070154909090839750236057779099384827927756293827147870515211171965048) else
  if u=4 then (69,114790037815064971588268484660792295310290567989254804751437506867374542949711224967368603358261652383607129662691999323129209126076145533487028732233808775120611392646318606018028626441578484551156130375778518949959410104854074528263809783175560101903578653916409589340829592551255865109670528114677919169606888350065232339498545573614413673380443909601639478728228780152342869339264241721581673649928670432515501473435592966964007950157429100491746162419491534732258133548925857269384919245950936293905130903037942483973453778332668437874766147616297624775825208589733378124286280340360205690928919644) else
  if u=5 then (63,521438078464599988390566313034392875025113738101387943698433985935748976744383407711210618240617349035158342819790448605580510425134196618417799004765133911906995422650469211452523580276428126101465017671398398723967206065065694739082268893330463784130113143270205675262072881873188000992456483473785170944448524613753255147792947183393912792908790112411926628962750897266031624074628578304376654093913473852684884399686897225435635934963668676198866719471006208963059049801245947475405044006495264633071280870290110262408811047454) else
  if u=6 then (56,68761512822985089184671071928677380829378274251701232244687494724923787518870089398142727628670552702530603421202317442956981417663924557679151134932826927412162088380188953756281272527931644692415991785913363740199021976536150513483914876044438252552475515458243862224487814267204661063543853517598310448468716068261252556522621472485151471466287875138157878375013568417085463774367265609820277751984693260047239009252548162733251856135914469228266116021) else
  if u=7 then (50,16210496560158121190542484577817915514368176168835780399782803257643306637101629603937531927459570511835574849878743602050688073093140334767789672425633435501050939715362050816230443002427968058802992918377722705058025088840981990491845255460819936338522199947659623930005353756137481459862016181352713299426215347890014634944784016448075948744120265176649211443947289340639918264645000041550) else
  if u=8 then (46,3449037000680480306049072219427366371118198065190407747208670835267069095870122228539013927833902616261698365013774540495340333424477626653448808561224980230054179001672295164740137041403000401927865543862134050913442992961610660279387967122796012047009836710150921772027546956860614983459308331674926837855458896979269186779079941803395448497020) else
  if u=9 then (46,173289190670431652764796139294505404619166102590488525237194462734241209187229754948780929588348306602976853080290485650946177751126785075014543790362805492930261005510679992324642729545775869773152323671913688680204336358629588194436585517505735908754074382521941024049011652102594927715271450157324655189784017121687975362717258792) else
  if u=10 then (47,464266768274101218028342978432435256120759160371297126208364596758572517267395420149655954295396746250165047853023727785469851506459627453066974713379906735043189616031586140178773352474236126178599522649881141745647615450509567893603228303106012285272614515526734504043714422787193316795383284477192688325764487989353124251) else
  if u=11 then (47,138920161405112963963698205072996786120862454231612381198499210279414856302099282580808508542186465896536538415019017080496319739859256247752937368819241757735558912717889174635110323540152282468774812970448091547387752608584471006998933770875344723747013560992376711836917979667612942381204943898150423393517001) else
  if u=12 then (46,9571738222063762521968143961261631213565041704616819433519724895389417333522927077263446994772966098718851817005086320920918816017245514134169680839279434221028531443271056335989216790774774066166461082243367255625637898495744748234673064266212273129698482800742523394453208632958777765186) else
  if u=13 then (46,7566583437353841720319835910080359922611618198538245670445719310557055180642051215224159435206069519180389341421478478251278630447747208578106395626963290243112119737485437948393070120962259589395329495794274789931169168841209949433966065071938156205002177612421808674272791697) else
  if u=14 then (46,31061451879831209461439263694646694399885343934950975881567265767111366001084639866410772438577521843960317158780232025081701617165467106318652733210547235911823887370271825083314846469961253725976764323759581296470724092232320415413126854583697894004583878212425) else
  if u=15 then (45,5546395415537047037302380452573985909321165099906295143220338774389785250595733052313819000892958833838869533672260912446658457524453097719855778324721043498380329505939049604865528892932615680878320967943739859924158268856088521302125226596516) else
  if u=16 then (45,43509762134542028498765931244624011188205971155722759559757991044866248886001345286219509218373982415405828119627784962243960203890063297379726787415273110985270087390755116289730257094272823926833504579228328016439065522274013007) else
  if u=17 then (45,4731191894607800225223573488108591977073732079390694940522909728886586887455064165627871628468609945074560272417547958523337418548324158258156943613657243908626611131264440878234033376202244372480666919805985055680036) else
  if u=18 then (45,6539050278604879687646064886258987211648382510309951452033907583959706862863734884744087592677991958560465013955327719154905221158357218733510207287193821352160473742549991194895240244620279822408545812) else
  if u=19 then (45,3958834198502987422942063039147747711049389744122623473304035611680499484099997306175914577423358305596535475505022820071981216789072682130153391790166862200266180340016899857733667155118400) else
  if u=20 then (44,1076652211387777902810540549119929864409744656939847458071190920022670960223942083184596708895028763769822246693590483793325287197953729420477273199865331476011038716496894) else
  if u=21 then (45,2828362886487472503315520494786562941988479231131937975825886084727249761100755690569784647639039594816888196040721730839128956829172885584018243140410264011625541) else
  if u=22 then (46,21867453622658652998100465658237431911015634644332638838979734319642504824516109783398208789624296587774860935467137436172043183630545477083604505290535) else
  if u=23 then (45,2540096652474848549622094684138500177233556873224521438298737347046153318120463910877555951468301422519447048406682954823915647500633007) else
  if u=24 then (45,3960931938581289795927275253873840601406533086421944101847009552832911117491451305609725335732990736154247268644018817210) else
  if u=25 then (45,418370723396612346898911670644724039912363861826520293338208641044020938467382195490047353694315539027132026) else
  if u=26 then (46,7066327646031983702501167279649097698641748348573867474562611593054669175770114616359253135469242) else
  if u=27 then (49,29483852283917544920144144311604079436593288077918034793140125253272240300315712111814801) else
  if u=28 then (51,46707787009200308345284026122630159619671494585260302629334068086329763359325) else
  if u=29 then (55,417691904359630270045870190873572356710388874045285827549533482834) else
  if u=30 then (56,300688071414287239152417524657751469156733959046290) else
  if u=31 then (62,16339959344862814893059081100992438428) else
  if u=32 then (66,8235579695692707089) else
  (0,0)

set_option maxHeartbeats 5000000 in
private def p0 : {r : ℕ // simple 33 S P r=true} := ⟨0, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p1 : {r : ℕ // simple 33 S P r=true} := ⟨1, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p2 : {r : ℕ // simple 33 S P r=true} := ⟨2, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p3 : {r : ℕ // simple 33 S P r=true} := ⟨3, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p4 : {r : ℕ // simple 33 S P r=true} := ⟨4, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p5 : {r : ℕ // simple 33 S P r=true} := ⟨5, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p6 : {r : ℕ // simple 33 S P r=true} := ⟨6, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p7 : {r : ℕ // simple 33 S P r=true} := ⟨7, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p8 : {r : ℕ // simple 33 S P r=true} := ⟨8, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p9 : {r : ℕ // simple 33 S P r=true} := ⟨9, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p10 : {r : ℕ // simple 33 S P r=true} := ⟨10, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p11 : {r : ℕ // simple 33 S P r=true} := ⟨11, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p12 : {r : ℕ // simple 33 S P r=true} := ⟨12, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p13 : {r : ℕ // simple 33 S P r=true} := ⟨13, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p14 : {r : ℕ // simple 33 S P r=true} := ⟨14, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p15 : {r : ℕ // simple 33 S P r=true} := ⟨15, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p16 : {r : ℕ // simple 33 S P r=true} := ⟨16, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p17 : {r : ℕ // simple 33 S P r=true} := ⟨17, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p18 : {r : ℕ // simple 33 S P r=true} := ⟨18, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p19 : {r : ℕ // simple 33 S P r=true} := ⟨19, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p20 : {r : ℕ // simple 33 S P r=true} := ⟨20, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p21 : {r : ℕ // simple 33 S P r=true} := ⟨21, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p22 : {r : ℕ // simple 33 S P r=true} := ⟨22, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p23 : {r : ℕ // simple 33 S P r=true} := ⟨23, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p24 : {r : ℕ // simple 33 S P r=true} := ⟨24, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p25 : {r : ℕ // simple 33 S P r=true} := ⟨25, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p26 : {r : ℕ // simple 33 S P r=true} := ⟨26, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p27 : {r : ℕ // simple 33 S P r=true} := ⟨27, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p28 : {r : ℕ // simple 33 S P r=true} := ⟨28, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p29 : {r : ℕ // simple 33 S P r=true} := ⟨29, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p30 : {r : ℕ // simple 33 S P r=true} := ⟨30, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p31 : {r : ℕ // simple 33 S P r=true} := ⟨31, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p32 : {r : ℕ // simple 33 S P r=true} := ⟨32, by decide +kernel⟩
set_option maxHeartbeats 5000000 in
private def p33 : {r : ℕ // simple 33 S P r=true} := ⟨33, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
theorem ok (x : Fin 34) : simple 33 S P x.val=true := by
  fin_cases x
  · exact p0.property
  · exact p1.property
  · exact p2.property
  · exact p3.property
  · exact p4.property
  · exact p5.property
  · exact p6.property
  · exact p7.property
  · exact p8.property
  · exact p9.property
  · exact p10.property
  · exact p11.property
  · exact p12.property
  · exact p13.property
  · exact p14.property
  · exact p15.property
  · exact p16.property
  · exact p17.property
  · exact p18.property
  · exact p19.property
  · exact p20.property
  · exact p21.property
  · exact p22.property
  · exact p23.property
  · exact p24.property
  · exact p25.property
  · exact p26.property
  · exact p27.property
  · exact p28.property
  · exact p29.property
  · exact p30.property
  · exact p31.property
  · exact p32.property
  · exact p33.property

end Short33

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3.H1 := by
  intro k hk
  rcases hk with rfl | ⟨hl,hu⟩
  · exact JointAquila.simple_middle (k:=15) (S:=Short15.S) Short15.P (by decide) Short15.ok
  interval_cases k
  · exact JointAquila.simple_middle (k:=18) (S:=Short18.S) Short18.P (by decide) Short18.ok
  · exact JointAquila.simple_middle (k:=19) (S:=Short19.S) Short19.P (by decide) Short19.ok
  · exact JointAquila.simple_middle (k:=20) (S:=Short20.S) Short20.P (by decide) Short20.ok
  · exact JointAquila.simple_middle (k:=21) (S:=Short21.S) Short21.P (by decide) Short21.ok
  · exact JointAquila.simple_middle (k:=22) (S:=Short22.S) Short22.P (by decide) Short22.ok
  · exact JointAquila.simple_middle (k:=23) (S:=Short23.S) Short23.P (by decide) Short23.ok
  · exact JointAquila.simple_middle (k:=24) (S:=Short24.S) Short24.P (by decide) Short24.ok
  · exact JointAquila.simple_middle (k:=25) (S:=Short25.S) Short25.P (by decide) Short25.ok
  · exact JointAquila.simple_middle (k:=26) (S:=Short26.S) Short26.P (by decide) Short26.ok
  · exact JointAquila.simple_middle (k:=27) (S:=Short27.S) Short27.P (by decide) Short27.ok
  · exact JointAquila.simple_middle (k:=28) (S:=Short28.S) Short28.P (by decide) Short28.ok
  · exact JointAquila.simple_middle (k:=29) (S:=Short29.S) Short29.P (by decide) Short29.ok
  · exact JointAquila.simple_middle (k:=30) (S:=Short30.S) Short30.P (by decide) Short30.ok
  · exact JointAquila.simple_middle (k:=31) (S:=Short31.S) Short31.P (by decide) Short31.ok
  · exact JointAquila.simple_middle (k:=32) (S:=Short32.S) Short32.P (by decide) Short32.ok
  · exact JointAquila.simple_middle (k:=33) (S:=Short33.S) Short33.P (by decide) Short33.ok

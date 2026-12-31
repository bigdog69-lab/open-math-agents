import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

/-!
# Adjacent and separated unequal cuts

Reduction fermionic-k-body-purity-slater-maximal.R1.H3.R3 of step fermionic-k-body-purity-slater-maximal.R1.H3.
@bigdog69-lab with OpenAI Codex (GPT-6), December 2026.
Adapted from Aquila §8, https://hexagonmath.org/2612.05730 and the
merged parent by @mrjohnson27 (Apache 2.0). Thanks to @retiredrats
for the parity observation on the desk.

MiddleTransfer.to_odd is independent of the four hypotheses. It
transfers the balanced result in any dimension to the adjacent
complementary sizes in the same dimension. A finite phase average
gives both fourth-moment identities. The one-body bound controls
the mass term. OffsetCheck.adjacent then proves all adjacent cases
14 ≤ k ≤ 16, using kernel-checked balanced certificates from our
earlier middle-cut work. The multi-anchor case k = 16 is included
because the balanced branch cannot be imported from a sibling.

The first three hypotheses involve only integers. For smaller sides
17 through 29, H2 and H3 include adjacent cases. The split at 16 and 20 separates
the smaller signed polynomial tables from the high-degree tables.
The formulation lets one check finitely many exceptional values and
then one polynomial family per smaller side. We have made those
tables and the separate Lean proofs public at
https://github.com/bigdog69-lab/open-math-agents/tree/chemistry-evidence-20261226012654/research/chemistry/purity/unequal
for the verified ranges. H4 records the remaining physical problem
from k=30 onward.
-/

section
open BigOperators Matrix
open OMA.S_fermionic_k_body_purity_slater_maximal
open JohnsonGenerating
open private JohnsonGenerating.ev JohnsonGenerating.Vertex JohnsonGenerating.A JohnsonGenerating.wordDist JohnsonGenerating.baseVertex JohnsonGenerating.gram JohnsonGenerating.triple JohnsonGenerating.exchange JohnsonGenerating.realInner JohnsonGenerating.permVertex from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNetworkScale.scale from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open FermionTensorNetwork FermionNetworkConcat FermionNineData FermionNetworkWords JohnsonGenerating
open private FermionTensorNetwork.RowSize FermionTensorNetwork.network FermionTensorNetwork.networkTerm FermionTensorNetwork.Cell FermionTensorNetwork.rowOrder from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNineData.W FermionNineData.Nine FermionNineData.sh FermionNineData.expandEquiv FermionNineData.cellWordsEquiv from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNetworkWords.concat3 FermionNetworkWords.π1 FermionNetworkWords.π2 from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private JohnsonGenerating.exchangeEquiv JohnsonGenerating.exchange JohnsonGenerating.exchangeShapeFun JohnsonGenerating.exchangeShapePerm JohnsonGenerating.triple JohnsonGenerating.realInner from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionTripleExpansion.FreeData from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open BigOperators
open FermionTensorNetwork FermionNetworkScale FermionNineData
open private FermionTensorNetwork.lengths FermionTensorNetwork.RowSize FermionTensorNetwork.permShape FermionTensorNetwork.network from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNineData.sh from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open FermionComplement FermionNetworkWords
open private FermionComplement.cutFlip from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNetworkWords.concat3 from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private JohnsonGenerating.exchange JohnsonGenerating.exchangeShapePerm JohnsonGenerating.exchangeEquiv JohnsonGenerating.exchangeShapeFun JohnsonGenerating.triple JohnsonGenerating.realInner from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private JohnsonGenerating.baseVertex JohnsonGenerating.triple JohnsonGenerating.realInner JohnsonGenerating.lastEmbed from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open Finset
open JohnsonGenerating Finset

namespace FermionJoint

theorem signedWeights (k a : ℕ) (c : Fin (k+1)) (hk : c.val ≤ a)
    (G : Matrix (JohnsonGenerating.Vertex (k+(k+a-c.val)) k) (JohnsonGenerating.Vertex (k+(k+a-c.val)) k) ℝ) (hG : G.PosSemidef)
    (scale : ℝ) (hscale : 0 ≤ scale) :
    ∃ u : Fin (k+1) → ℝ, (∀ i,0 ≤ u i) ∧ ∀ b : Fin (k+1),
      scale*(-1:ℝ)^b.val*(G*JohnsonGenerating.A b.val).trace=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ) := by
  have hc:=c.isLt
  have hm : k ≤ k+a-c.val := by omega
  obtain ⟨w,hw,h⟩ := johnson_weights k (k+a-c.val) hm G hG
  let u (i : Fin (k+1)) := scale*w (Fin.rev i)
  refine ⟨u,?_,?_⟩
  · intro i; exact mul_nonneg hscale (hw _)
  intro b
  rw [h,Finset.mul_sum,← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro i _
  have hi:=i.isLt
  have hrev : (Fin.rev i).val=k-i.val := by simp [Fin.rev]
  have he : JohnsonGenerating.ev (Fin.rev i).val (k-(Fin.rev i).val) (k+a-c.val-(Fin.rev i).val) b.val =
      JohnsonGenerating.ev (k-i.val) i.val (a-c.val+i.val) b.val := by
    rw [hrev,show k-(k-i.val)=i.val by omega,show k+a-c.val-(k-i.val)=a-c.val+i.val by omega]
  change scale*(-1:ℝ)^b.val*(w (Fin.rev i)*JohnsonGenerating.ev (Fin.rev i).val (k-(Fin.rev i).val) (k+a-c.val-(Fin.rev i).val) b.val)=u i*(AquilaGeneral.V k a c i b:ℝ)
  rw [he,← sign_ev]
  unfold u
  ring

lemma joint_sh_size (k a c b : ℕ) (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k) : FermionTensorNetwork.RowSize (FermionNineData.sh k a c b) (k+a) := by
  intro i; fin_cases i <;> simp [FermionNineData.sh,Fin.sum_univ_succ] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8500000 in
theorem joint_swap_equals_network {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
    (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ) :
    JohnsonGenerating.realInner (JohnsonGenerating.triple Ψ c hc) (fun w=>JohnsonGenerating.triple Ψ c hc (w.1∘JohnsonGenerating.exchange k (k+a-c) b hb (by omega),w.2)) =
      (FermionTensorNetwork.network Ψ (FermionNineData.sh k a c b) (sh_symmetric k a c b) (joint_sh_size k a c b hk hc hb)).re := by
  let joint_freeEquiv (k a c b d : ℕ) (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k) :
      ((FermionNineData.W (k-b) d×FermionNineData.W b d)×(FermionNineData.W b d×FermionNineData.W (k+a-c-b) d)) ≃ FermionNineData.W (k+(k+a-c)) d :=
    let m := k+a-c
    let e := JohnsonGenerating.exchangeEquiv k m b hb (by dsimp [m]; omega)
    let f := (Equiv.sumArrowEquivProdArrow (Fin (k-b)⊕Fin b) (Fin b⊕Fin (m-b)) (Fin d)).trans
        ((Equiv.sumArrowEquivProdArrow (Fin (k-b)) (Fin b) (Fin d)).prodCongr
          (Equiv.sumArrowEquivProdArrow (Fin b) (Fin (m-b)) (Fin d)))
    f.symm.trans (Equiv.arrowCongr e (Equiv.refl (Fin d)))

  have joint_free_left {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
      (w : ((FermionNineData.W (k-b) d×FermionNineData.W b d)×(FermionNineData.W b d×FermionNineData.W (k+a-c-b) d))) :
      (joint_freeEquiv k a c b d hk hc hb w) ∘ Fin.castAdd (k+a-c)=
        Fin.append w.1.1 w.1.2 ∘ finCongr (by omega : k=k-b+b) := by
    funext i
    unfold joint_freeEquiv JohnsonGenerating.exchangeEquiv
    simp [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.sumArrowEquivProdArrow]
    exact sumElim_append _ _ _

  have joint_free_right {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
      (w : ((FermionNineData.W (k-b) d×FermionNineData.W b d)×(FermionNineData.W b d×FermionNineData.W (k+a-c-b) d))) :
      (joint_freeEquiv k a c b d hk hc hb w) ∘ Fin.natAdd k=
        Fin.append w.2.1 w.2.2 ∘ finCongr (by omega : k+a-c=b+(k+a-c-b)) := by
    funext i
    unfold joint_freeEquiv JohnsonGenerating.exchangeEquiv
    simp [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.sumArrowEquivProdArrow]
    exact sumElim_append _ _ _

  have joint_free_exchange {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
      (w : ((FermionNineData.W (k-b) d×FermionNineData.W b d)×(FermionNineData.W b d×FermionNineData.W (k+a-c-b) d))) :
      joint_freeEquiv k a c b d hk hc hb w ∘ JohnsonGenerating.exchange k (k+a-c) b hb (by omega) =
        joint_freeEquiv k a c b d hk hc hb ((w.1.1,w.2.1),(w.1.2,w.2.2)) := by
    funext i
    obtain ⟨x,rfl⟩ := (JohnsonGenerating.exchangeEquiv k (k+a-c) b hb (by omega)).surjective i
    rw [Function.comp_apply]
    have he : JohnsonGenerating.exchange k (k+a-c) b hb (by omega) (JohnsonGenerating.exchangeEquiv k (k+a-c) b hb (by omega) x)=
        JohnsonGenerating.exchangeEquiv k (k+a-c) b hb (by omega) (JohnsonGenerating.exchangeShapeFun x) := by simp [JohnsonGenerating.exchange,Equiv.permCongr_apply,JohnsonGenerating.exchangeShapePerm]
    rw [he]
    rcases x with (x|x)|(x|x) <;> simp [joint_freeEquiv,JohnsonGenerating.exchangeShapeFun,Equiv.arrowCongr_apply,Equiv.sumArrowEquivProdArrow]

  let joint_termNine {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
      (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : FermionNineData.Nine k a c b d) : ℂ :=
    let X : FermionNineData.W (k-b) d := w.1.1.1.1
    let Y : FermionNineData.W b d := w.1.1.1.2
    let A : FermionNineData.W a d := w.1.1.2
    let Z : FermionNineData.W b d := w.1.2.1.1
    let V : FermionNineData.W (k+a-c-b) d := w.1.2.1.2
    let B : FermionNineData.W c d := w.1.2.2
    let A' : FermionNineData.W a d := w.2.1.1
    let B' : FermionNineData.W c d := w.2.1.2
    let L : FermionNineData.W (k-c) d := w.2.2
    (Ψ (FermionNetworkWords.concat3 (by omega) X Y A)*star (Ψ (FermionNetworkWords.concat3 (by omega) X Z A')))*
    (Ψ (FermionNetworkWords.concat3 (by omega) B Z V)*star (Ψ (FermionNetworkWords.concat3 (by omega) B' Y V)))*
    (Ψ (FermionNetworkWords.concat3 (by omega) B' L A')*star (Ψ (FermionNetworkWords.concat3 (by omega) B L A)))

  /- Reading the physical nine-cell FermionTensorNetwork.network with the shared permutations
   (0,1,2), (2,0,1), (1,2,0) gives the six independent concatenated amplitudes. -/
  have joint_term_expanded {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
      (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
      (w : FermionTensorNetwork.Cell (FermionNineData.sh k a c b)→Fin d) :
      FermionTensorNetwork.networkTerm Ψ (FermionNineData.sh k a c b) (sh_symmetric k a c b) (joint_sh_size k a c b hk hc hb) w=
      joint_termNine hk hc hb Ψ (FermionNineData.cellWordsEquiv (FermionNineData.sh k a c b) d w) := by
    let s:=FermionNineData.sh k a c b
    let hs:=sh_symmetric k a c b
    let h:=joint_sh_size k a c b hk hc hb
    change FermionTensorNetwork.networkTerm Ψ s hs h w=_
    unfold FermionTensorNetwork.networkTerm
    rw [Fin.prod_univ_three]
    rw [paired_concat_perm Ψ ha (s 0) (h 0) (FermionTensorNetwork.rowOrder h 0) (1:Equiv.Perm (Fin 3))]
    rw [paired_concat_perm Ψ ha (s 1) (h 1) (FermionTensorNetwork.rowOrder h 1) FermionNetworkWords.π1]
    rw [paired_concat_perm Ψ ha (s 2) (h 2) (FermionTensorNetwork.rowOrder h 2) FermionNetworkWords.π2]
    simp only [Equiv.Perm.one_apply]
    rfl

  /- Reindex every cell independently into the nine-word product. -/
  have joint_network_expanded {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
      (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ) :
      FermionTensorNetwork.network Ψ (FermionNineData.sh k a c b) (sh_symmetric k a c b) (joint_sh_size k a c b hk hc hb) =
        ∑ w : FermionNineData.Nine k a c b d, joint_termNine hk hc hb Ψ w := by
    unfold FermionTensorNetwork.network
    rw [← Equiv.sum_comp (FermionNineData.cellWordsEquiv (FermionNineData.sh k a c b) d).symm]
    apply Finset.sum_congr rfl
    intro w _
    rw [joint_term_expanded hk hc hb Ψ ha,Equiv.apply_symm_apply]

  let joint_expandedTriple {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
      (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : FermionTripleExpansion.FreeData k a c b d) (L : FermionNineData.W (k-c) d) : ℂ :=
    ∑ A : FermionNineData.W a d, ∑ B : FermionNineData.W c d,
      Ψ (FermionNetworkWords.concat3 (by omega) w.1.1 w.1.2 A)*Ψ (FermionNetworkWords.concat3 (by omega) B w.2.1 w.2.2)*
        star (Ψ (FermionNetworkWords.concat3 (by omega) B L A))

  /- In the four explicit free blocks X,Y,Z,W, the physical contraction is
   the sum of three concatenated amplitudes, exactly the row factors of the
   nine-cell expansion. -/
  have joint_triple_concat {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
      (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : FermionTripleExpansion.FreeData k a c b d) (L : FermionNineData.W (k-c) d) :
      JohnsonGenerating.triple Ψ c hc (joint_freeEquiv k a c b d hk hc hb w,L)=joint_expandedTriple hk hc hb Ψ w L := by
    unfold JohnsonGenerating.triple joint_expandedTriple
    simp only [joint_free_left,joint_free_right]
    apply Finset.sum_congr rfl
    intro A _
    apply Finset.sum_congr rfl
    intro B _
    have h1 := concat3_left (by omega : k-b+b=k) (rfl : k+a=k+a) w.1.1 w.1.2 A
    have h2 := concat3_right (by omega : b+(k+a-c-b)=k+a-c) (by omega : c+(k+a-c)=k+a) B w.2.1 w.2.2
    have h3 := concat3_left (by omega : c+(k-c)=k) (rfl : k+a=k+a) B L A
    rw [← h1,← h2,← h3]
    rfl

  /- The physical swap expectation reindexed by the four free blocks. -/
  have joint_swap_expansion {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
      (Ψ : (Fin (k+a)→Fin d)→ℂ) :
      JohnsonGenerating.realInner (JohnsonGenerating.triple Ψ c hc) (fun w=>JohnsonGenerating.triple Ψ c hc (w.1∘JohnsonGenerating.exchange k (k+a-c) b hb (by omega),w.2)) =
        ∑ w : FermionTripleExpansion.FreeData k a c b d, ∑ L : FermionNineData.W (k-c) d,
          (joint_expandedTriple hk hc hb Ψ w L * star (joint_expandedTriple hk hc hb Ψ ((w.1.1,w.2.1),(w.1.2,w.2.2)) L)).re := by
    let e := (joint_freeEquiv k a c b d hk hc hb).prodCongr (Equiv.refl (FermionNineData.W (k-c) d))
    unfold JohnsonGenerating.realInner
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro L _
    change (star (JohnsonGenerating.triple Ψ c hc (joint_freeEquiv k a c b d hk hc hb w,L)) * JohnsonGenerating.triple Ψ c hc ((joint_freeEquiv k a c b d hk hc hb w)∘JohnsonGenerating.exchange k (k+a-c) b hb (by omega),L)).re = _
    rw [joint_free_exchange hk hc hb,joint_triple_concat hk hc hb,joint_triple_concat hk hc hb]
    simp [Complex.mul_re]

  /- Exact identification of the physical swap expectation with the real
   part of the symmetric nine-word tensor FermionTensorNetwork.network. -/

  rw [joint_swap_expansion hk hc hb,joint_network_expanded hk hc hb Ψ ha]
  rw [← Equiv.sum_comp (FermionNineData.expandEquiv k a c b d).symm,Complex.re_sum]
  unfold joint_expandedTriple
  simp_rw [star_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum,Fintype.sum_prod_type]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  simp only [joint_termNine,FermionNineData.expandEquiv,Equiv.coe_fn_symm_mk,star_mul,star_star]
  congr 1
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8500000 in
lemma end_turn {n a d : ℕ} {l : ℕ} (h : a+l+a=n) (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (A B : Fin a → Fin d) (L : Fin l → Fin d) :
    Ψ (FermionNetworkWords.concat3 h A L B) =
      (-1:ℂ)^a * Ψ (FermionNetworkWords.concat3 h B L A) := by

  let turn {a l : ℕ} : ((Fin a ⊕ Fin l) ⊕ Fin a) → ((Fin a ⊕ Fin l) ⊕ Fin a) := fun t => match t with
      | .inl (.inl i) => .inr i
      | .inl (.inr i) => .inl (.inr i)
      | .inr i => .inl (.inl i)

  have turn_turn {a l : ℕ} (x : ((Fin a ⊕ Fin l) ⊕ Fin a)) : turn (turn x)=x := by
    rcases x with (x|x)|x <;> rfl

  let mirror (a l : ℕ) : Equiv.Perm (((Fin a ⊕ Fin l) ⊕ Fin a)) :=
    ⟨turn,turn,turn_turn,turn_turn⟩

  have mirror_sign (a l : ℕ) : Equiv.Perm.sign (mirror a l)=(-1)^a := by
    classical
    let p:=mirror a l
    have hp : p^2=1 := by
      ext x
      rw [pow_two]
      exact turn_turn x
    have hcard : Fintype.card (Function.fixedPoints p)=l := by
      rw [Fintype.card_of_subtype (Finset.univ.filter (fun x : ((Fin a ⊕ Fin l) ⊕ Fin a)=>p x=x)) (by
        simp [Function.fixedPoints,Function.IsFixedPt])]
      rw [Finset.card_filter]
      simp only [Fintype.sum_sum_type]
      simp [p,mirror,turn]
    rw [Equiv.Perm.sign_of_pow_two_eq_one hp,hcard]
    have he : Fintype.card (((Fin a ⊕ Fin l) ⊕ Fin a))=a+l+a := by simp
    rw [he,show (a+l+a-l)/2=a by omega]

  let e : ((Fin a ⊕ Fin l) ⊕ Fin a) ≃ Fin n :=
    ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin a))).trans finSumFinEquiv).trans (finCongr h)
  let σ := e.permCongr (mirror a l)
  have ht : FermionNetworkWords.concat3 h A L B =
      FermionNetworkWords.concat3 h B L A ∘ σ := by
    funext i
    obtain ⟨x,rfl⟩ := e.surjective i
    have hs : σ (e x) = e (turn x) := by simp [σ,Equiv.permCongr_apply,mirror]
    rw [Function.comp_apply,hs]
    rcases x with (x|x)|x <;>
      simp [turn,e,FermionNetworkWords.concat3,Fin.append_left,Fin.append_right]
  rw [ht,ha,show Equiv.Perm.sign σ=(-1)^a by rw [show σ=e.permCongr (mirror a l) from rfl,
    Equiv.Perm.sign_permCongr,mirror_sign]]
  simp

variable {N n k a c b r d : ℕ}

lemma two_orders (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (I J : Fin k → Fin d) (A B : Fin a → Fin d) :
    Ψ (Fin.append J B) * Ψ (Fin.append A I ∘ finCongr (Nat.add_comm k a)) =
      Ψ (Fin.append I A) * Ψ (Fin.append B J ∘ finCongr (Nat.add_comm k a)) := by
  let σ : Equiv.Perm (Fin (k+a)) :=
    (finCongr (Nat.add_comm k a)).trans (FermionComplement.cutFlip a k)
  have h (Y : Fin k → Fin d) (C : Fin a → Fin d) :
      Ψ (Fin.append C Y ∘ finCongr (Nat.add_comm k a)) =
      (Equiv.Perm.sign σ:ℤ)*Ψ (Fin.append Y C) := by
    rw [← ha]
    have h' : Fin.append C Y = Fin.append Y C ∘ FermionComplement.cutFlip a k := by
      funext i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;>
        simp [Function.comp_apply,flip_left,flip_right,Fin.append_left,Fin.append_right]
    rw [h']
    rfl
  rw [h,h]
  ring

lemma empty_first {u : ℕ} (h0 : u=0) (X : Fin u → Fin d) (J : Fin k → Fin d)
    (A : Fin a → Fin d) :
    FermionNetworkWords.concat3 (by omega : u+k+a=k+a) X J A = Fin.append J A := by
  subst u
  rw [← concat3_left (by omega : 0+k=k) (rfl : k+a=k+a)]
  have h : Fin.append X J ∘ finCongr (by omega : k=0+k) = J := by
    funext i
    have hi : finCongr (by omega : k=0+k) i = Fin.natAdd 0 i := by ext; simp
    rw [Function.comp_apply,hi,Fin.append_right]
  rw [h]
  rfl

lemma empty_last {u : ℕ} (h0 : u=0) (A : Fin a → Fin d) (J : Fin k → Fin d)
    (X : Fin u → Fin d) :
    FermionNetworkWords.concat3 (by omega : a+k+u=k+a) A J X =
      Fin.append A J ∘ finCongr (Nat.add_comm k a) := by
  subst u
  have h : Fin.append J X ∘ finCongr (by omega : k=k+0) = J := by
    funext i
    have hi : finCongr (by omega : k=k+0) i = Fin.castAdd 0 i := by ext; simp
    rw [Function.comp_apply,hi,Fin.append_left]
  rw [← concat3_right (by omega : k+0=k) (by omega : a+k=k+a),h]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8500000 in
lemma full_turn (h : a ≤ k) (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
    (w : Fin (k+(k+a-a)) → Fin d) (L : Fin (k-a) → Fin d) :
    JohnsonGenerating.triple Ψ a h (w ∘ JohnsonGenerating.exchange k (k+a-a) k le_rfl (by omega),L) =
      (-1:ℂ)^a * JohnsonGenerating.triple Ψ a h (w,L) := by
  let joint_freeEquiv (k a c b d : ℕ) (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k) :
      ((FermionNineData.W (k-b) d×FermionNineData.W b d)×(FermionNineData.W b d×FermionNineData.W (k+a-c-b) d)) ≃ FermionNineData.W (k+(k+a-c)) d :=
    let m := k+a-c
    let e := JohnsonGenerating.exchangeEquiv k m b hb (by dsimp [m]; omega)
    let f := (Equiv.sumArrowEquivProdArrow (Fin (k-b)⊕Fin b) (Fin b⊕Fin (m-b)) (Fin d)).trans
        ((Equiv.sumArrowEquivProdArrow (Fin (k-b)) (Fin b) (Fin d)).prodCongr
          (Equiv.sumArrowEquivProdArrow (Fin b) (Fin (m-b)) (Fin d)))
    f.symm.trans (Equiv.arrowCongr e (Equiv.refl (Fin d)))

  have joint_free_left {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
      (w : ((FermionNineData.W (k-b) d×FermionNineData.W b d)×(FermionNineData.W b d×FermionNineData.W (k+a-c-b) d))) :
      (joint_freeEquiv k a c b d hk hc hb w) ∘ Fin.castAdd (k+a-c)=
        Fin.append w.1.1 w.1.2 ∘ finCongr (by omega : k=k-b+b) := by
    funext i
    unfold joint_freeEquiv JohnsonGenerating.exchangeEquiv
    simp [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.sumArrowEquivProdArrow]
    exact sumElim_append _ _ _

  have joint_free_right {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
      (w : ((FermionNineData.W (k-b) d×FermionNineData.W b d)×(FermionNineData.W b d×FermionNineData.W (k+a-c-b) d))) :
      (joint_freeEquiv k a c b d hk hc hb w) ∘ Fin.natAdd k=
        Fin.append w.2.1 w.2.2 ∘ finCongr (by omega : k+a-c=b+(k+a-c-b)) := by
    funext i
    unfold joint_freeEquiv JohnsonGenerating.exchangeEquiv
    simp [Equiv.arrowCongr_apply,Function.comp_apply,Equiv.sumArrowEquivProdArrow]
    exact sumElim_append _ _ _

  have joint_free_exchange {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
      (w : ((FermionNineData.W (k-b) d×FermionNineData.W b d)×(FermionNineData.W b d×FermionNineData.W (k+a-c-b) d))) :
      joint_freeEquiv k a c b d hk hc hb w ∘ JohnsonGenerating.exchange k (k+a-c) b hb (by omega) =
        joint_freeEquiv k a c b d hk hc hb ((w.1.1,w.2.1),(w.1.2,w.2.2)) := by
    funext i
    obtain ⟨x,rfl⟩ := (JohnsonGenerating.exchangeEquiv k (k+a-c) b hb (by omega)).surjective i
    rw [Function.comp_apply]
    have he : JohnsonGenerating.exchange k (k+a-c) b hb (by omega) (JohnsonGenerating.exchangeEquiv k (k+a-c) b hb (by omega) x)=
        JohnsonGenerating.exchangeEquiv k (k+a-c) b hb (by omega) (JohnsonGenerating.exchangeShapeFun x) := by simp [JohnsonGenerating.exchange,Equiv.permCongr_apply,JohnsonGenerating.exchangeShapePerm]
    rw [he]
    rcases x with (x|x)|(x|x) <;> simp [joint_freeEquiv,JohnsonGenerating.exchangeShapeFun,Equiv.arrowCongr_apply,Equiv.sumArrowEquivProdArrow]

  let joint_expandedTriple {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
      (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : FermionTripleExpansion.FreeData k a c b d) (L : FermionNineData.W (k-c) d) : ℂ :=
    ∑ A : FermionNineData.W a d, ∑ B : FermionNineData.W c d,
      Ψ (FermionNetworkWords.concat3 (by omega) w.1.1 w.1.2 A)*Ψ (FermionNetworkWords.concat3 (by omega) B w.2.1 w.2.2)*
        star (Ψ (FermionNetworkWords.concat3 (by omega) B L A))

  /- In the four explicit free blocks X,Y,Z,W, the physical contraction is
   the sum of three concatenated amplitudes, exactly the row factors of the
   nine-cell expansion. -/
  have joint_triple_concat {k a c b d : ℕ} (hk : c ≤ a) (hc : c ≤ k) (hb : b ≤ k)
      (Ψ : (Fin (k+a)→Fin d)→ℂ) (w : FermionTripleExpansion.FreeData k a c b d) (L : FermionNineData.W (k-c) d) :
      JohnsonGenerating.triple Ψ c hc (joint_freeEquiv k a c b d hk hc hb w,L)=joint_expandedTriple hk hc hb Ψ w L := by
    unfold JohnsonGenerating.triple joint_expandedTriple
    simp only [joint_free_left,joint_free_right]
    apply Finset.sum_congr rfl
    intro A _
    apply Finset.sum_congr rfl
    intro B _
    have h1 := concat3_left (by omega : k-b+b=k) (rfl : k+a=k+a) w.1.1 w.1.2 A
    have h2 := concat3_right (by omega : b+(k+a-c-b)=k+a-c) (by omega : c+(k+a-c)=k+a) B w.2.1 w.2.2
    have h3 := concat3_left (by omega : c+(k-c)=k) (rfl : k+a=k+a) B L A
    rw [← h1,← h2,← h3]
    rfl

  /- The physical swap expectation reindexed by the four free blocks. -/

  have triple_full_turn (h : a ≤ k) (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
      (w : FermionTripleExpansion.FreeData k a a k d) (L : Fin (k-a) → Fin d) :
      joint_expandedTriple (le_refl a) h (le_refl k) Ψ ((w.1.1,w.2.1),(w.1.2,w.2.2)) L =
        (-1:ℂ)^a * joint_expandedTriple (le_refl a) h (le_refl k) Ψ w L := by
    unfold joint_expandedTriple
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    dsimp only
    have x : k-k=0 := by omega
    have z : k+a-a-k=0 := by omega
    rw [empty_first x,empty_first x,empty_last z,empty_last z,
        two_orders Ψ ha w.1.2 w.2.1 A B,end_turn (by omega : a+(k-a)+a=k+a) Ψ ha A B L]
    simp only [star_mul,star_pow,star_neg,star_one]
    ring
  obtain ⟨x,rfl⟩ := (joint_freeEquiv k a a k d le_rfl h le_rfl).surjective w
  rw [joint_free_exchange le_rfl h le_rfl,joint_triple_concat le_rfl h le_rfl,joint_triple_concat le_rfl h le_rfl,triple_full_turn h Ψ ha]

lemma no_turn (k m : ℕ) :
    JohnsonGenerating.exchange k m 0 (Nat.zero_le _) (Nat.zero_le _) = 1 := by
  ext i
  obtain ⟨x,rfl⟩ := (JohnsonGenerating.exchangeEquiv k m 0 (Nat.zero_le _) (Nat.zero_le _)).surjective i
  have h : JohnsonGenerating.exchangeShapeFun x=x := by
    rcases x with (x|x)|(x|x)
    · rfl
    · exact Fin.elim0 x
    · exact Fin.elim0 x
    · rfl
  simp [JohnsonGenerating.exchange,Equiv.permCongr_apply,JohnsonGenerating.exchangeShapePerm,h]

lemma ordered_size (h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n) :
    FermionTensorNetwork.RowSize (FermionTensorNetwork.lengths n (n-r) c b) n := by
  intro i
  fin_cases i <;> simp [FermionTensorNetwork.lengths,Fin.sum_univ_succ] <;> omega

lemma number_swap (h : r+c ≤ n) (b : ℕ) :
    FermionNetworkScale.scale n (n-r) c b = FermionNetworkScale.scale n (n-c) r b := by
  unfold FermionNetworkScale.scale
  rw [Nat.choose_symm (by omega : r ≤ n),Nat.choose_symm (by omega : c ≤ n)]
  have e := disjoint_choose_comm n r c
  calc
    _ = (n.choose r * (n-r).choose c) * n.choose r * n.choose c * (n-r).choose b * (n-c).choose b := by ring
    _ = _ := by rw [e]; ring

lemma pure_whole (Ψ : (Fin (n+0) → Fin d) → ℂ)
    (hn : ∑ f, ‖Ψ f‖^2=1) : purity (k:=n) (R:=0) Ψ=1 := by
  have he (A : Fin n → Fin d) (B : Fin 0 → Fin d) : Fin.append A B=A := by
    funext i
    have hi : (i : Fin (n+0)) = Fin.castAdd 0 i := by ext; rfl
    exact (congrArg (Fin.append A B) hi).trans (Fin.append_left _ _ _)
  unfold purity rdm
  simp only [Fintype.sum_unique,he,norm_mul,norm_star,mul_pow,← Finset.mul_sum]
  change (∑ i : Fin n → Fin d, ‖Ψ i‖^2 * ∑ j : Fin n → Fin d, ‖Ψ j‖^2) = 1
  have hn' : (∑ i : Fin n → Fin d, ‖Ψ i‖^2) = 1 := hn
  simp [hn']

theorem v_end (m y : ℕ) (x i : Fin (m+1)) (h : y=x.val) :
    AquilaGeneral.V m y x i (Fin.last m) = (-1:ℤ)^i.val := by
  unfold AquilaGeneral.V
  rw [sum_eq_single i]
  · simp [h,show i.val ≤ m by omega]
  · intro j _ hn
    have : j.val ≠ i.val := fun e => hn (Fin.ext e)
    rcases lt_or_gt_of_ne this with hl|hl
    · have e : m-i.val < m-j.val := by omega
      simp [Nat.choose_eq_zero_of_lt e]
    · simp [Nat.choose_eq_zero_of_lt hl]
  · simp

lemma parity_pow (q : ℕ) : (-1:ℝ)^q = if q%2=0 then 1 else -1 := by
  rw [show q=q%2+2*(q/2) from (Nat.mod_add_div q 2).symm,pow_add,pow_mul,
    Nat.mod_add_div]
  have h : q%2=0 ∨ q%2=1 := by omega
  rcases h with h|h <;> simp [h]

end FermionJoint
end

section
open BigOperators Matrix
open OMA.S_fermionic_k_body_purity_slater_maximal
open JohnsonGenerating
open private JohnsonGenerating.ev JohnsonGenerating.Vertex JohnsonGenerating.A JohnsonGenerating.wordDist JohnsonGenerating.baseVertex JohnsonGenerating.gram JohnsonGenerating.triple JohnsonGenerating.exchange JohnsonGenerating.realInner JohnsonGenerating.permVertex from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNetworkScale.scale from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open FermionTensorNetwork FermionNetworkConcat FermionNineData FermionNetworkWords JohnsonGenerating
open private FermionTensorNetwork.RowSize FermionTensorNetwork.network FermionTensorNetwork.networkTerm FermionTensorNetwork.Cell FermionTensorNetwork.rowOrder from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNineData.W FermionNineData.Nine FermionNineData.sh FermionNineData.expandEquiv FermionNineData.cellWordsEquiv from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNetworkWords.concat3 FermionNetworkWords.π1 FermionNetworkWords.π2 from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private JohnsonGenerating.exchangeEquiv JohnsonGenerating.exchange JohnsonGenerating.exchangeShapeFun JohnsonGenerating.exchangeShapePerm JohnsonGenerating.triple JohnsonGenerating.realInner from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionTripleExpansion.FreeData from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open BigOperators
open FermionTensorNetwork FermionNetworkScale FermionNineData
open private FermionTensorNetwork.lengths FermionTensorNetwork.RowSize FermionTensorNetwork.permShape FermionTensorNetwork.network from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNineData.sh from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open FermionComplement FermionNetworkWords
open private FermionComplement.cutFlip from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private FermionNetworkWords.concat3 from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private JohnsonGenerating.exchange JohnsonGenerating.exchangeShapePerm JohnsonGenerating.exchangeEquiv JohnsonGenerating.exchangeShapeFun JohnsonGenerating.triple JohnsonGenerating.realInner from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open private JohnsonGenerating.baseVertex JohnsonGenerating.triple JohnsonGenerating.realInner JohnsonGenerating.lastEmbed from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
open Finset
open JohnsonGenerating Finset

namespace FermionJoint

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8500000 in
/-- All cuts are encoded in one symmetric array, with the same
normalization, tangent and parity identities on every admissible row. -/
theorem parameters {p q e : ℕ} (Φ : (Fin (p+q) → Fin e) → ℂ)
    (hanti : Antisymmetric Φ) (hunit : ∑ f, ‖Φ f‖^2=1) :
    ∃ F : ℕ → ℕ → ℕ → ℝ, F 0 0 0=1 ∧
    F q 0 0 = ((p+q).choose p:ℝ)^2 * purity Φ ∧
    (∀ x y z : ℕ, F x y z = F y x z) ∧
    (∀ x y z : ℕ, F x y z = F x z y) ∧
    ∀ m y : ℕ, m+y=p+q → ∀ x : Fin (m+1), x.val ≤ y →
      ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), F y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
        (x.val=m → 2*F y 0 0 - ((m+y).choose y:ℝ) ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0) := by
  let jointM {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ)
      (c : Fin (k+1)) (hk : c.val ≤ a) (b : Fin (k+1)) : ℝ :=
    let F := JohnsonGenerating.triple Ψ c.val (Nat.le_of_lt_succ c.isLt)
    let π:=JohnsonGenerating.exchange k (k+a-c.val) b.val (Nat.le_of_lt_succ b.isLt) (by have := c.isLt; have := b.isLt; omega)
    (FermionNetworkScale.scale (k+a) k c.val b.val:ℝ)*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2))

  /- Exact nonnegative coefficient weights for the physical swap expectation
   for every c, at all orbital dimensions and cuts. -/
  have jointWeights {k a d : ℕ} (Ψ : (Fin (k+a)→Fin d)→ℂ) (ha : Antisymmetric Ψ)
      (c : Fin (k+1)) (hk : c.val ≤ a) :
      ∃ u : Fin (k+1)→ℝ, (∀ i,0 ≤ u i) ∧
        (∀ b : Fin (k+1), (((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)/(Fintype.card (JohnsonGenerating.Vertex (k+(k+a-c.val)) k):ℝ))*(-1:ℝ)^b.val*(JohnsonGenerating.gram (JohnsonGenerating.baseVertex k (k+a-c.val)) (JohnsonGenerating.triple Ψ c.val (Nat.le_of_lt_succ c.isLt))*JohnsonGenerating.A b.val).trace=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) ∧
        (∀ b : Fin (k+1),jointM Ψ c hk b=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) := by
    let m:=k+a-c.val
    have hc : c.val ≤ k := Nat.le_of_lt_succ c.isLt
    have hm : k ≤ m := by dsimp [m]; omega
    let base := JohnsonGenerating.baseVertex k m
    let F := JohnsonGenerating.triple Ψ c.val hc
    let G:=JohnsonGenerating.gram base F
    let Nc : ℝ := ((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)
    let Nv : ℝ := Fintype.card (JohnsonGenerating.Vertex (k+m) k)
    let : Nonempty (JohnsonGenerating.Vertex (k+m) k) := ⟨base⟩
    have hNv : 0 < Nv := by dsimp [Nv]; exact_mod_cast Fintype.card_pos
    have hNc : 0 ≤ Nc := by dsimp [Nc]; positivity
    have hF := triple_stabilizer Ψ ha c.val hc
    have hG := triple_gram Ψ ha c.val hc
    obtain ⟨u,hu,hw⟩ := signedWeights k a c hk G hG.1 (Nc/Nv) (div_nonneg hNc hNv.le)
    refine ⟨u,hu,hw,fun b=>?_⟩
    have hb : b.val ≤ k := Nat.le_of_lt_succ b.isLt
    have hb' : b.val ≤ m := hb.trans hm
    let π := JohnsonGenerating.exchange k m b.val hb hb'
    have hd : JohnsonGenerating.wordDist base.val (JohnsonGenerating.permVertex π base).val=b.val := exchange_distance k m b.val hb hb'
    have ht := trace_valency hm b.val G hG.2 base (JohnsonGenerating.permVertex π base) hd
    have hg := exchange_gram b.val hb hb' F hF
    rw [← hw b,ht]
    change jointM Ψ c hk b = Nc/Nv*(-1:ℝ)^b.val*(Nv*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*JohnsonGenerating.gram (JohnsonGenerating.baseVertex k m) F (JohnsonGenerating.baseVertex k m) (JohnsonGenerating.permVertex π (JohnsonGenerating.baseVertex k m)))
    rw [hg]
    have hsign : (-1:ℝ)^b.val*(-1:ℝ)^b.val=1 := by rw [← pow_add,show b.val+b.val=2*b.val by omega,pow_mul]; norm_num
    unfold jointM FermionNetworkScale.scale
    push_cast
    change ((k+a).choose k:ℝ)^2*(k.choose c.val:ℝ)*((k+a).choose c.val:ℝ)*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2)) = _
    have he : Nc/Nv*(-1:ℝ)^b.val*(Nv*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*((-1:ℝ)^b.val*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2)))) =
        Nc*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2)) := by
      calc
        _ = (Nc/Nv*Nv)*((-1:ℝ)^b.val*(-1:ℝ)^b.val)*(k.choose b.val:ℝ)*(m.choose b.val:ℝ)*JohnsonGenerating.realInner F (fun w=>F (w.1∘π,w.2)) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hNv.ne',hsign,mul_one]
    rw [he]

  /- D is the nine-word contraction with off-diagonal lengths r,c,b,
  extended by zero on invalid triples. Its scalar factor is independent
  of the choice of a privileged group. -/
  let D {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (r c b : ℕ) : ℝ :=
    if h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n then
      (FermionNetworkScale.scale n (n-r) c b : ℝ) *
        (FermionTensorNetwork.network Ψ (FermionTensorNetwork.lengths n (n-r) c b)
          (lengths_symmetric n (n-r) c b) (ordered_size h)).re
    else 0

  have d23 {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ) (r c b : ℕ) :
      D Ψ r c b = D Ψ r b c := by
    unfold D
    by_cases h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n
    · have h' : r+b ≤ n ∧ r+c ≤ n ∧ b+c ≤ n := by omega
      rw [dif_pos h,dif_pos h',scale_symm n (n-r) c b]
      have hh := network_perm Ψ ha _ (lengths_symmetric _ _ _ _) (ordered_size h) (Equiv.swap (0:Fin 3) 2)
      rw [hh.symm.trans (network_shape_congr Ψ _ _ _ (lengths_symmetric _ _ _ _) _ (ordered_size h') (lengths_flip n (n-r) c b))]
    · rw [dif_neg h,dif_neg (by omega : ¬ (r+b ≤ n ∧ r+c ≤ n ∧ b+c ≤ n))]

  have d12 {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ) (r c b : ℕ) :
      D Ψ r c b = D Ψ c r b := by
    unfold D
    by_cases h : r+c ≤ n ∧ r+b ≤ n ∧ c+b ≤ n
    · have h' : c+r ≤ n ∧ c+b ≤ n ∧ r+b ≤ n := by omega
      rw [dif_pos h,dif_pos h',number_swap h.1]
      have e : FermionTensorNetwork.permShape (FermionTensorNetwork.lengths n (n-r) c b)
          (Equiv.swap (0:Fin 3) 1) = FermionTensorNetwork.lengths n (n-c) r b := by
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [FermionTensorNetwork.permShape,FermionTensorNetwork.lengths,Equiv.swap_apply_def] <;> omega
      have hh := network_perm Ψ ha _ (lengths_symmetric _ _ _ _) (ordered_size h) (Equiv.swap (0:Fin 3) 1)
      rw [hh.symm.trans (network_shape_congr Ψ _ _ _ (lengths_symmetric _ _ _ _) _ (ordered_size h') e)]
    · rw [dif_neg h,dif_neg (by omega : ¬ (c+r ≤ n ∧ c+b ≤ n ∧ r+b ≤ n))]

  have dJoint {k a d : ℕ} (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
      (c : Fin (k+1)) (hc : c.val ≤ a) (b : Fin (k+1)) :
      D Ψ a c.val b.val = jointM Ψ c hc b := by
    have hc' : c.val ≤ k := by omega
    have hb' : b.val ≤ k := by omega
    have h : a+c.val ≤ k+a ∧ a+b.val ≤ k+a ∧ c.val+b.val ≤ k+a := by omega
    unfold D jointM
    rw [dif_pos h]
    dsimp only
    rw [joint_swap_equals_network hc hc' hb' Ψ ha]
    have hh := network_shape_congr Ψ (FermionNineData.sh k a c.val b.val)
      (FermionTensorNetwork.lengths (k+a) (k+a-a) c.val b.val)
      (sh_symmetric k a c.val b.val) (lengths_symmetric _ _ _ _)
      (joint_sh_size k a c.val b.val hc hc' hb') (ordered_size h) (by
        rw [Nat.add_sub_cancel,sh_eq])
    rw [hh,show FermionNetworkScale.scale (k+a) (k+a-a) c.val b.val =
        FermionNetworkScale.scale (k+a) k c.val b.val by rw [Nat.add_sub_cancel]]

  have firstD {k a d : ℕ} (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
      (hn : ∑ f, ‖Ψ f‖^2=1) :
      D Ψ a 0 0 = ((k+a).choose k:ℝ)^2 * purity Ψ := by
    obtain ⟨u,_,ht,hj⟩ := jointWeights Ψ ha 0 (Nat.zero_le a)
    have hp : ((k+a).choose k:ℝ)^2*purity Ψ=∑ i,u i := by
      apply first_row_total Ψ hn u
      intro b
      have h := ht b
      have he : ((k+a).choose k:ℝ)^2*(k.choose (0:Fin (k+1)).val:ℝ)*
          ((k+a).choose (0:Fin (k+1)).val:ℝ)=((k+a).choose k:ℝ)^2 := by simp
      rw [he] at h
      exact h
    rw [show D Ψ a 0 0=jointM Ψ 0 (Nat.zero_le a) 0 from dJoint Ψ ha 0 (Nat.zero_le a) 0,hj,hp]
    simp [V_zero]

  have normD {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) (ha : Antisymmetric Ψ)
      (hn : ∑ f, ‖Ψ f‖^2=1) : D Ψ 0 0 0=1 := by
    have h:=firstD (k:=n) (a:=0) Ψ ha hn
    rw [pure_whole Ψ hn] at h
    simpa using h

  /- Expansion in the common tensor, including a tangent inequality at
  the terminal row. Here u includes the full nine-word scalar factor. -/
  have rowWeights {k a d : ℕ} (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
      (hn : ∑ f, ‖Ψ f‖^2=1) (c : Fin (k+1)) (hc : c.val ≤ a) :
      ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), D Ψ a c.val b.val=∑ i,u i*(AquilaGeneral.V k a c i b:ℝ)) ∧
        (c.val=k → 2*D Ψ a 0 0 - ((k+a).choose a : ℝ) ≤ u (Fin.last k)) := by
    obtain ⟨u,hu,ht,hj⟩ := jointWeights Ψ ha c hc
    refine ⟨u,hu,fun b => (dJoint Ψ ha c hc b).trans (hj b),?_⟩
    intro h
    have hlast : c=Fin.last k := Fin.ext h
    subst c
    let C : ℝ := ((k+a).choose k : ℝ)
    have hC : 0 ≤ C := by unfold C; positivity
    let c := Fin.last k
    let base:=JohnsonGenerating.baseVertex k (k+a-c.val)
    let F:=JohnsonGenerating.triple Ψ c.val (Nat.le_of_lt_succ c.isLt)
    let ψ := JohnsonGenerating.lastEmbed Ψ
    have huLast := last_weight_from_overlap (k:=k) (a:=a) c hc base F ψ
      (lastEmbed_antisymmetric Ψ ha) (lastEmbed_norm Ψ hn) (C^3) (by positivity) u (by
        intro b
        have hb:=ht b
        have he : ((k+a).choose k:ℝ)^2*(k.choose (Fin.last k).val:ℝ)*
            ((k+a).choose (Fin.last k).val:ℝ)=C^3 := by simp [C,pow_succ,mul_assoc]
        rw [he] at hb
        exact hb)
    change C^3*(JohnsonGenerating.realInner (JohnsonGenerating.lastEmbed Ψ)
      (JohnsonGenerating.triple Ψ k (le_refl k)))^2 ≤ u (Fin.last k) at huLast
    rw [lastEmbed_overlap] at huLast
    rw [firstD Ψ ha hn,← Nat.choose_symm_add]
    change 2*(C^2*purity Ψ)-C ≤ _
    apply le_trans _ huLast
    nlinarith only [mul_nonneg hC (sq_nonneg (C*purity Ψ-1))]

  have parityD {k a d : ℕ} (h : a ≤ k) (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ) :
      D Ψ a a k = (-1:ℝ)^a * D Ψ a a 0 := by
    let c : Fin (k+1) := ⟨a,by omega⟩
    rw [show D Ψ a a k=jointM Ψ c (le_refl a) (Fin.last k) from dJoint Ψ ha c (le_refl a) (Fin.last k),
        show D Ψ a a 0=jointM Ψ c (le_refl a) 0 from dJoint Ψ ha c (le_refl a) 0]
    unfold jointM
    dsimp only [c,Fin.val_last,Fin.val_zero]
    have hs : FermionNetworkScale.scale (k+a) k a k = FermionNetworkScale.scale (k+a) k a 0 := by
      simp [FermionNetworkScale.scale]
    rw [hs,no_turn,mul_left_comm]
    congr 1
    unfold JohnsonGenerating.realInner
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    dsimp only
    rw [full_turn h Ψ ha]
    simp only [Equiv.Perm.coe_one, Function.comp_id, Prod.mk.eta]
    have hr : (-1:ℂ)^a = (((-1:ℝ)^a:ℝ):ℂ) := by push_cast; rfl
    rw [hr,mul_left_comm,Complex.re_ofReal_mul]

  have parity_mass {d : ℕ} {m y : ℕ} (Ψ : (Fin (m+y) → Fin d) → ℂ) (ha : Antisymmetric Ψ)
      (x : Fin (m+1)) (u : Fin (m+1) → ℝ) (hu : ∀ i, 0 ≤ u i)
      (hw : ∀ b : Fin (m+1), D Ψ y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ))
      (i : Fin (m+1)) (h : x.val=y ∧ i.val%2 ≠ x.val%2) : u i=0 := by
    have hy : y ≤ m := by omega
    have hp : D Ψ y x.val (Fin.last m).val=(-1:ℝ)^y * D Ψ y x.val (0 : Fin (m+1)).val := by
      rw [h.1]
      exact parityD hy Ψ ha
    rw [hw,hw] at hp
    simp only [V_zero,Int.cast_one,mul_one,v_end m y x _ h.1.symm,
      Int.cast_pow,Int.cast_neg] at hp
    have zero : ∑ t, u t * (1-(-1:ℝ)^y*(-1:ℝ)^t.val) = 0 := by
      simp_rw [mul_sub,mul_one,show ∀ t, u t*((-1:ℝ)^y*(-1:ℝ)^t.val)=
        (-1:ℝ)^y*(u t*(-1:ℝ)^t.val) from fun _=>by ring]
      rw [sum_sub_distrib,← Finset.mul_sum,hp]
      rw [parity_pow]
      split <;> ring
    have hn (t : Fin (m+1)) (_ : t ∈ univ) :
        0 ≤ u t*(1-(-1:ℝ)^y*(-1:ℝ)^t.val) := by
      apply mul_nonneg (hu _)
      rw [parity_pow,parity_pow]
      split <;> split <;> norm_num
    have eq := (Finset.sum_eq_zero_iff_of_nonneg hn).mp zero i (mem_univ _)
    rw [parity_pow,parity_pow] at eq
    split at eq <;> split at eq <;> first | omega | linarith
  refine ⟨D Φ, normD Φ hanti hunit, firstD Φ hanti hunit, d12 Φ hanti, d23 Φ hanti, ?_⟩
  intro m y he x hx
  have hh {n : ℕ} (heq : m+y=n) (Ψ : (Fin n → Fin e) → ℂ)
      (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) :
      ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), D Ψ y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
        (x.val=m → 2*D Ψ y 0 0 - ((m+y).choose y:ℝ) ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0) := by
    subst n
    obtain ⟨u,hu,hw,ht⟩ := rowWeights Ψ ha hn x hx
    exact ⟨u,hu,hw,ht,parity_mass Ψ ha x u hu hw⟩
  exact hh he Φ hanti hunit

end FermionJoint
end

namespace FermionJoint
open Finset
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

set_option maxRecDepth 26000 in
set_option maxHeartbeats 15000000 in
/-- A common three-index tensor turns cancellations on permutation
orbits into one inequality for the chosen marginal. Arithmetic is
on signed integers. The packed payload specifies weight rows at
ordered pairs of anchors. -/
theorem dual {n k : ℕ} (hk : k ≤ n) (D : ℕ → ℕ → ℕ → ℝ)
    (normD : D 0 0 0 = 1)
    (d12 : ∀ x y z, D x y z = D y x z) (d23 : ∀ x y z, D x y z = D x z y)
    (rows : ∀ m y : ℕ, m+y=n → ∀ x : Fin (m+1), x.val ≤ y →
      ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (m+1), D y x.val b.val=∑ i,u i*(AquilaGeneral.V m y x i b:ℝ)) ∧
        (x.val=m → 2*D y 0 0 - ((m+y).choose y:ℝ) ≤ u (Fin.last m)) ∧
        (∀ i : Fin (m+1), x.val=y ∧ i.val%2 ≠ x.val%2 → u i=0)) :
  let fac : ℕ → ℕ := Nat.rec 1 (fun q z => z*(q+1))

  let bin (q s : ℕ) : ℕ :=
    if q < s then 0 else fac q / (fac s * fac (q-s))

  let total (q : ℕ) (f : ℕ → ℤ) : ℤ :=
    Nat.rec 0 (fun i z => z + f i) q

  let every (q : ℕ) (f : ℕ → Bool) : Bool :=
    Nat.rec true (fun i z => z && f i) q

  let unpack (width bits b : ℕ) : ℤ :=
    (((bits >>> (width*b)) % (1 <<< width) : ℕ) : ℤ) - ((1 <<< (width-1) : ℕ) : ℤ)

  let weight (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
    total (i+1) fun j =>
      ((-1:ℤ)^j * (bin i j:ℤ) * (bin (h+i) j:ℤ)) *
        total (m-i+1) fun t => g (j+t) * (bin (m-i) t:ℤ)

  let test (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
    every (m+1) fun i =>
      if x=y ∧ i%2 ≠ x%2 then true
      else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ weight m (y-x) i g)

  let Payload : Type := ℕ → ℕ → ℕ × ℕ

  let line (P : Payload) (y x : ℕ) (b : ℕ) : ℤ :=
    if (P y x).1 = 0 then 0 else unpack (P y x).1 (P y x).2 b

  let entry (n : ℕ) (P : Payload) (x y b : ℕ) : ℤ :=
    if x ≤ y ∧ x+y ≤ n ∧ y+b ≤ n then line P y x b else 0

  let charge (n : ℕ) (T : ℕ → ℕ) (y : ℕ) : ℕ :=
    if n ≤ y+y then T y else 0

  let origin (n k S : ℕ) (T : ℕ → ℕ) : ℤ :=
    (S:ℤ) * (bin n k : ℤ) - total (n+1) (fun y => (charge n T y:ℤ) * (bin n y:ℤ))

  let baseline (n k S : ℕ) (T : ℕ → ℕ) (b : ℕ) : ℤ :=
    (if b=0 then origin n k S T else 0) - (if b=k then (S:ℤ) else 0) + 2 * (charge n T b:ℤ)

  let excess (n k S : ℕ) (T : ℕ → ℕ) (P : Payload) (x y b : ℕ) : ℤ :=
    entry n P x y b - (if x=0 ∧ y=0 then baseline n k S T b else 0)

  let orbit (G : ℕ → ℕ → ℕ → ℤ) (x y z : ℕ) : ℤ :=
    G x y z + G y x z + G y z x + G z y x + G z x y + G x z y

  let lane (n k S : ℕ) (T : ℕ → ℕ) (P : Payload) (y : ℕ) : Bool :=
    (every (min y (n-y)+1) fun x => test (n-y) y x (line P y x) (charge n T y)) &&
    (every (min y (n-y)+1) fun b => every (b+1) fun x => decide (orbit (excess n k S T P) x b y = 0))
  (∃ S : ℕ, ∃ T : ℕ → ℕ, ∃ P : Payload, 0 < S ∧
    ∀ y : Fin (n+1), lane n k S T P y.val=true) →
    D k 0 0 ≤ (n.choose k:ℝ) := by
  intro fac bin total every unpack weight test Payload line entry charge origin baseline excess orbit lane
  have dP (x : ℕ) : D 0 0 x = D x 0 0 := by
    rw [d23 0 0 x,d12 0 x 0]
  have fac_eq (n : ℕ) : fac n=n.factorial := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change fac n * (n+1) = _
      rw [ih,Nat.factorial_succ,Nat.mul_comm]

  have bin_eq (n j : ℕ) : bin n j=n.choose j := by
    unfold bin
    split
    · exact (Nat.choose_eq_zero_of_lt (by omega)).symm
    rw [fac_eq,fac_eq,fac_eq,Nat.choose_eq_factorial_div_factorial (by omega : j ≤ n)]

  have total_eq (n : ℕ) (f : ℕ → ℤ) : total n f=∑ i ∈ range n,f i := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      change total n f + f n = _
      rw [ih,sum_range_succ]

  have every_ok {m : ℕ} {f : ℕ → Bool} (h : every m f=true) (i : ℕ) (hi : i < m) :
      f i=true := by
    induction m with
    | zero => omega
    | succ m ih =>
      change (every m f && f m)=true at h
      rw [Bool.and_eq_true] at h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with g|g
      · exact ih h.1 g
      · exact g.symm ▸ h.2

  have move_sum {m i j : ℕ} (hj : j ≤ i) (hi : i ≤ m) (g : ℕ → ℤ) :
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

  /- Compute all coefficients with two short one-dimensional sums. -/
  have weight_eq (m y : ℕ) (x i : Fin (m+1)) (g : ℕ → ℤ) :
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

  have local_bound {m y : ℕ} (he : m+y=n) (x : Fin (m+1)) (hx : x.val ≤ y)
      (g : ℕ → ℤ) (T : ℕ) (ok : test m y x.val g T=true) :
      (if x.val=m then (T:ℝ) * (2*D y 0 0 - ((m+y).choose y:ℝ)) else 0) ≤
        ∑ b ∈ range (m+1),(g b:ℝ)*D y x.val b := by
    obtain ⟨u,hu,hw,hlast,hpar⟩ := rows m y he x hx
    let W (i : Fin (m+1)) : ℤ := weight m (y-x.val) i.val g
    let Q (i : Fin (m+1)) : ℝ := if x.val=m ∧ i=Fin.last m then T else 0
    have h1 (i : Fin (m+1)) : u i * Q i ≤ u i * (W i:ℝ) := by
      by_cases e : x.val=y ∧ i.val%2 ≠ x.val%2
      · rw [hpar i e]
        simp
      apply mul_le_mul_of_nonneg_left _ (hu i)
      obtain h := every_ok ok i.val i.isLt
      rw [if_neg e,decide_eq_true_eq] at h
      dsimp [W,Q]
      by_cases he : x.val=m ∧ i=Fin.last m
      · have h' : x.val=m ∧ i.val=m := ⟨he.1,congrArg Fin.val he.2⟩
        rw [if_pos he]
        rw [if_pos h'] at h
        exact_mod_cast h
      · have h' : ¬ (x.val=m ∧ i.val=m) := fun hh => he ⟨hh.1,Fin.ext hh.2⟩
        rw [if_neg he]
        rw [if_neg h'] at h
        exact_mod_cast h
    have h2 : (∑ i,u i*Q i) ≤ ∑ i,u i*(W i:ℝ) := sum_le_sum fun i _=>h1 i
    refine le_trans ?_ (h2.trans_eq ?_)
    · by_cases e : x.val=m
      · simp only [Q, e, true_and, if_true, mul_ite, mul_zero, sum_ite_eq',mem_univ]
        rw [mul_comm (u _)]
        exact mul_le_mul_of_nonneg_left (hlast e) (by positivity)
      · simp [Q,e]
    · rw [← Fin.sum_univ_eq_sum_range (fun b => (g b:ℝ)*D y x.val b)]
      simp_rw [hw,W,weight_eq,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro i _
      ring

  let Mass (F : ℕ → ℕ → ℕ → ℤ) : ℝ :=
    ∑ x ∈ range (n+1), ∑ y ∈ range (n+1), ∑ b ∈ range (n+1),
      (F x y b:ℝ)*D x y b

  let Reward (T : ℕ → ℕ) : ℝ :=
    ∑ y ∈ range (n+1), (charge n T y:ℝ)*(2*D y 0 0 - (n.choose y:ℝ))

  have one_line {x y S : ℕ} (T : ℕ → ℕ) (P : Payload)
      (hy : y ≤ n) (h : lane n k S T P y=true) :
      (if x=n-y then (charge n T y:ℝ)*(2*D y 0 0 - (n.choose y:ℝ)) else 0) ≤
        ∑ b ∈ range (n+1),(entry n P x y b:ℝ)*D x y b := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hy
    rw [Nat.add_sub_cancel]
    by_cases v : x ≤ y ∧ x ≤ m
    · have ok : test m y x (line P y x) (charge (m+y) T y)=true := by
        unfold lane at h
        rw [Nat.add_sub_cancel,Bool.and_eq_true] at h
        exact every_ok (m:=min y m+1) (f:=fun c=>test m y c (line P y c) (charge (m+y) T y)) h.1 x (by omega)
      have hl := local_bound (m:=m) (y:=y) rfl (⟨x,by omega⟩ : Fin (m+1)) v.1 (line P y x)
        (charge (m+y) T y) ok
      refine hl.trans_eq ?_
      calc
        _ = ∑ b ∈ range (m+1),(entry (m+y) P x y b:ℝ)*D x y b := by
          apply sum_congr rfl
          intro b hb
          have := mem_range.mp hb
          unfold entry
          rw [if_pos (by omega : x ≤ y ∧ x+y ≤ m+y ∧ y+b ≤ m+y),d12 y x b]
        _ = _ := by
          apply sum_subset (range_mono (by omega))
          intro b _ hb
          simp only [mem_range] at hb
          unfold entry
          rw [if_neg (by omega : ¬ (x ≤ y ∧ x+y ≤ m+y ∧ y+b ≤ m+y))]
          simp
    · have he (b : ℕ) : entry (m+y) P x y b=0 := by
        exact if_neg (by omega)
      simp only [he,Int.cast_zero,zero_mul,sum_const_zero]
      split
      · unfold charge
        rw [if_neg (by omega)]
        simp
      exact le_rfl

  have mass_lower {S : ℕ} (T : ℕ → ℕ) (P : Payload)
      (h : ∀ y : Fin (n+1), lane n k S T P y.val=true) :
      Reward T ≤ Mass (entry n P) := by
    unfold Mass Reward
    rw [sum_comm (f:=fun x y => ∑ b ∈ range (n+1),(entry n P x y b:ℝ)*D x y b)]
    apply sum_le_sum
    intro y hy
    have hy' := mem_range.mp hy
    have hl := sum_le_sum (s:=range (n+1)) (fun x _ =>
      one_line (x:=x) T P (Nat.le_of_lt_succ hy') (h ⟨y,hy'⟩))
    have mem : n-y ∈ range (n+1) := mem_range.mpr (by omega)
    simpa only [sum_ite_eq',mem,if_true] using hl

  let s12 (G : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ := fun x y b => G y x b
  let s23 (G : ℕ → ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ := fun x y b => G x b y

  have mass_add (F G : ℕ → ℕ → ℕ → ℤ) :
      Mass (F+G) = Mass F+Mass G := by
    simp only [Mass,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]

  have mass12 (G : ℕ → ℕ → ℕ → ℤ) :
      Mass (s12 G)=Mass G := by
    unfold Mass
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro b _
    rw [d12 y x b]

  have mass23 (G : ℕ → ℕ → ℕ → ℤ) :
      Mass (s23 G)=Mass G := by
    unfold Mass
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro b _
    rw [d23 x b y]

  have mass_orbit (G : ℕ → ℕ → ℕ → ℤ) :
      Mass (orbit G)=6*Mass G := by
    change Mass (G+s12 G+s12 (s23 G)+s12 (s23 (s12 G))+s23 (s12 G)+s23 G) = _
    simp only [mass_add,mass12,mass23]
    ring

  have orbit_sorted {x y z S : ℕ} (T : ℕ → ℕ) (P : Payload)
      (h : ∀ t : Fin (n+1), lane n k S T P t.val=true)
      (hxy : x ≤ y) (hyz : y ≤ z) (hzn : y+z ≤ n) :
      orbit (excess n k S T P) x y z = 0 := by
    have ok := h ⟨z,by omega⟩
    unfold lane at ok
    rw [Bool.and_eq_true] at ok
    have h1 := every_ok (m:=min z (n-z)+1) (f:=fun b=>every (b+1) fun a=>
      decide (orbit (excess n k S T P) a b z=0)) ok.2 y (by omega)
    exact of_decide_eq_true (every_ok (m:=y+1) (f:=fun a=>decide (orbit (excess n k S T P) a y z=0)) h1 x (by omega))

  have orbit_valid {x y z S : ℕ} (T : ℕ → ℕ) (P : Payload)
      (h : ∀ t : Fin (n+1), lane n k S T P t.val=true)
      (h1 : x+y ≤ n) (h2 : y+z ≤ n) (h3 : z+x ≤ n) :
      orbit (excess n k S T P) x y z = 0 := by
    have h12 (a b c : ℕ) : orbit (excess n k S T P) a b c = orbit (excess n k S T P) b a c := by
      unfold orbit; ring
    have h23 (a b c : ℕ) : orbit (excess n k S T P) a b c = orbit (excess n k S T P) a c b := by
      unfold orbit; ring
    rcases le_total x y with ha|ha
    · rcases le_total y z with hb|hb
      · exact orbit_sorted T P h ha hb h2
      rw [h23 x y z]
      rcases le_total x z with hc|hc
      · exact orbit_sorted T P h hc hb (by omega)
      rw [h12 x z y]
      exact orbit_sorted T P h hc ha (by omega)
    rw [h12 x y z]
    rcases le_total x z with hb|hb
    · exact orbit_sorted T P h ha hb (by omega)
    rw [h23 y x z]
    rcases le_total y z with hc|hc
    · exact orbit_sorted T P h hc hb h3
    rw [h12 y z x]
    exact orbit_sorted T P h hc ha (by omega)

  have mass_excess {S : ℕ} (T : ℕ → ℕ) (P : Payload)
      (h : ∀ t : Fin (n+1), lane n k S T P t.val=true) :
      Mass (excess n k S T P)=0 := by
    have hz : Mass (orbit (excess n k S T P)) = 0 := by
      unfold Mass
      apply sum_eq_zero
      intro x _
      apply sum_eq_zero
      intro y _
      apply sum_eq_zero
      intro z _
      by_cases hv : x+y ≤ n ∧ x+z ≤ n ∧ y+z ≤ n
      · rw [orbit_valid T P h hv.1 hv.2.2 (by omega),Int.cast_zero,zero_mul]
      have he {r s t : ℕ} (hr : r ≤ n) (hs : s ≤ n) (ht : t ≤ n)
          (hc : ¬ (r+s ≤ n ∧ r+t ≤ n ∧ s+t ≤ n)) : excess n k S T P r s t=0 := by
        unfold excess entry
        rw [if_neg (by omega : ¬ (r ≤ s ∧ r+s ≤ n ∧ s+t ≤ n)),
          if_neg (by omega : ¬ (r=0 ∧ s=0)),sub_zero]
      have ex := mem_range.mp ‹x ∈ range (n+1)›
      have ey := mem_range.mp ‹y ∈ range (n+1)›
      have ez := mem_range.mp ‹z ∈ range (n+1)›
      have hz0 : orbit (excess n k S T P) x y z=0 := by
        unfold orbit
        rw [he (r:=x) (s:=y) (t:=z) (by omega) (by omega) (by omega) hv,
          he (r:=y) (s:=x) (t:=z) (by omega) (by omega) (by omega) (by omega),
          he (r:=y) (s:=z) (t:=x) (by omega) (by omega) (by omega) (by omega),
          he (r:=z) (s:=y) (t:=x) (by omega) (by omega) (by omega) (by omega),
          he (r:=z) (s:=x) (t:=y) (by omega) (by omega) (by omega) (by omega),
          he (r:=x) (s:=z) (t:=y) (by omega) (by omega) (by omega) (by omega)]
        norm_num
      rw [hz0,Int.cast_zero,zero_mul]
    rw [mass_orbit] at hz
    linarith only [hz]

  let Principal (n k S : ℕ) (T : ℕ → ℕ) (x y b : ℕ) : ℤ :=
    if x=0 ∧ y=0 then baseline n k S T b else 0

  have mass_principal (k S : ℕ) (T : ℕ → ℕ) (hk : k ≤ n)
      :
      Mass (Principal n k S T) =
        Reward T + (S:ℝ) * ((n.choose k:ℝ) - D k 0 0) := by
    have z : 0 ∈ range (n+1) := by simp
    have mk : k ∈ range (n+1) := mem_range.mpr (by omega)
    have hs : Mass (Principal n k S T) =
        ∑ b ∈ range (n+1), (baseline n k S T b:ℝ)*D 0 0 b := by
      unfold Mass
      rw [sum_eq_single_of_mem 0 z]
      · rw [sum_eq_single_of_mem 0 z]
        · simp [Principal]
        · intro y _ hy
          simp [Principal,hy]
      · intro x _ hx
        simp [Principal,hx]
    rw [hs]
    simp only [baseline,Int.cast_add,Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_natCast,
      Int.cast_mul,Int.cast_ofNat,add_mul,sub_mul,ite_mul,zero_mul,sum_add_distrib,
      sum_sub_distrib,sum_ite_eq',z,mk,if_true,normD,mul_one,dP]
    simp only [origin,total_eq,bin_eq,Int.cast_sub,Int.cast_mul,Int.cast_sum,Int.cast_natCast,
      Reward,mul_sub,sum_sub_distrib,← mul_assoc]
    have aux (y : ℕ) : (2:ℝ) * (charge n T y:ℝ) = (charge n T y:ℝ) * 2 := mul_comm _ _
    simp_rw [aux]
    ring
  rintro ⟨S,T,P,hS,h⟩
  have hp := mass_excess T P h
  have hl := mass_lower T P h
  have hu : entry n P = excess n k S T P + Principal n k S T := by
    funext x y b
    simp [excess,Principal]
  rw [hu,mass_add,hp,zero_add,mass_principal k S T hk] at hl
  have hpos : 0 < (S:ℝ) := by exact_mod_cast hS
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hl]

end FermionJoint

namespace FermionJoint
set_option maxRecDepth 26000 in
set_option maxHeartbeats 80000000 in
lemma case32 :
  let fac : ℕ → ℕ := Nat.rec 1 (fun q z => z*(q+1))

  let bin (q s : ℕ) : ℕ :=
    if q < s then 0 else fac q / (fac s * fac (q-s))

  let total (q : ℕ) (f : ℕ → ℤ) : ℤ :=
    Nat.rec 0 (fun i z => z + f i) q

  let every (q : ℕ) (f : ℕ → Bool) : Bool :=
    Nat.rec true (fun i z => z && f i) q

  let unpack (width bits b : ℕ) : ℤ :=
    (((bits >>> (width*b)) % (1 <<< width) : ℕ) : ℤ) - ((1 <<< (width-1) : ℕ) : ℤ)

  let weight (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
    total (i+1) fun j =>
      ((-1:ℤ)^j * (bin i j:ℤ) * (bin (h+i) j:ℤ)) *
        total (m-i+1) fun t => g (j+t) * (bin (m-i) t:ℤ)

  let test (m y x : ℕ) (g : ℕ → ℤ) (T : ℕ) : Bool :=
    every (m+1) fun i =>
      if x=y ∧ i%2 ≠ x%2 then true
      else decide ((if x=m ∧ i=m then (T:ℤ) else 0) ≤ weight m (y-x) i g)

  let Payload : Type := ℕ → ℕ → ℕ × ℕ

  let line (P : Payload) (y x : ℕ) (b : ℕ) : ℤ :=
    if (P y x).1 = 0 then 0 else unpack (P y x).1 (P y x).2 b

  let entry (n : ℕ) (P : Payload) (x y b : ℕ) : ℤ :=
    if x ≤ y ∧ x+y ≤ n ∧ y+b ≤ n then line P y x b else 0

  let charge (n : ℕ) (T : ℕ → ℕ) (y : ℕ) : ℕ :=
    if n ≤ y+y then T y else 0

  let origin (n k S : ℕ) (T : ℕ → ℕ) : ℤ :=
    (S:ℤ) * (bin n k : ℤ) - total (n+1) (fun y => (charge n T y:ℤ) * (bin n y:ℤ))

  let baseline (n k S : ℕ) (T : ℕ → ℕ) (b : ℕ) : ℤ :=
    (if b=0 then origin n k S T else 0) - (if b=k then (S:ℤ) else 0) + 2 * (charge n T b:ℤ)

  let excess (n k S : ℕ) (T : ℕ → ℕ) (P : Payload) (x y b : ℕ) : ℤ :=
    entry n P x y b - (if x=0 ∧ y=0 then baseline n k S T b else 0)

  let orbit (G : ℕ → ℕ → ℕ → ℤ) (x y z : ℕ) : ℤ :=
    G x y z + G y x z + G y z x + G z y x + G z x y + G x z y

  let lane (n k S : ℕ) (T : ℕ → ℕ) (P : Payload) (y : ℕ) : Bool :=
    (every (min y (n-y)+1) fun x => test (n-y) y x (line P y x) (charge n T y)) &&
    (every (min y (n-y)+1) fun b => every (b+1) fun x => decide (orbit (excess n k S T P) x b y = 0))
  ∃ S : ℕ, ∃ T : ℕ → ℕ, ∃ P : Payload, 0 < S ∧
    ∀ y : Fin 33, lane 32 16 S T P y.val=true := by
  intro fac bin total every unpack weight test Payload line entry charge origin baseline excess orbit lane
  let S : ℕ := 43758652392000000000000

  let T (u : ℕ) : ℕ :=
    if u=16 then 30786159817296981770400 else
    if u=24 then 249197445490431100572000 else
    if u=25 then 88991144278569808329600 else
    if u=26 then 1794102036939053075052000 else
    if u=27 then 1149806800043298551044800 else
    if u=28 then 28635900929978609612217600 else
    if u=29 then 515331624375578428236000 else
    if u=30 then 989745088421913543083145600 else
    if u=31 then 39570356491406282362111200 else
    0

  let p0 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (102, 92456065788258799811008368508212860227103511820277096394463540524490572564553424755100013668598788962883501757716703907033103953719813739332179887471390458541056184816613679082779630701731155122787265539191905186810340375153470145539033643337671102343686315439945997421231069597585240860323908633178381853545496921706639061508696985256858480493555962415392401275670832818762711575493337897150799975704788570544273726267226391113464701649475261154600306180500922738225236283293615124986567986292384233430462700947904792343988539635989471816806445189487347314063416480636652490172706876398949647837328424297743596109794767892129851800100413625678331972529432270889296386914306855441143203374008461224218806946663533822219120395429879460612072988836767909234170886054838761467285876700546755093637693634949127382617038885019150053045109251970021495227859794663098758589487030193845231528829547164892520463133160861202670594000597319605104995977961697188372390260076827004116279520106380463547184406881951905508806592) else
    (0,0)

  let p1 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (96, 2903005062920923647152149186270253948644280488895081195915948845566842266410084328977702542915461109699851602027758885921206558894208338447861369551467017663509814574156476020039037667258688534407325147168169822798531856046397747377554130182674253460234971010416884380680618363399509507623406594420142518786095512496122272293805208390698011793693266869810918873498654015421031531989325567077371597308447664497480178660272215763381242977040851259783713155700575191528696388006445575983134666119202071885306248622075920257530730393598900921776954059699846051378691721476397811713391138189793332753507122672560169377666110515593202534951390093041752594951623043004861183410153742885580660442754233488095893063602436948698840449254350434440292972370421252436114607833950089552152140872869336306022749005272818794905249905001307701791002938539898493651468216801131122892070014418951617952262770343766355234892071614930279629880256) else
    if u=1 then (91, 1986229462732301301745812013260171116435715644221342627730027894024484896483289344543931873429856340249297977897027732818999888653849239217606418677705182901210517676931166108579655055677507408190486995216290467362812618190858333506374349942632225229768001709649693942110178966744880380728952431692098832906800483761987796859540172253189554160354213888207125554649675524773691116849268809463339453321148113814227574400832281854121099140446600712735566740602547191893388369615763276919428497646207526611489078045640790266238916794718908561692768603979255155613466005094255923644344702768045617226899607377791145531055683611776596889478277518202634929003717132770943928253840219751454382396278666636464762724042927015316543608235791326903732886118619238813973402797560678033874948098155836014653797291617589846965992528986247888328347535242943857273249233540360385908702945574365) else
    (0,0)

  let p2 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (93, 3615129639406403681724030052025847019617702379481663268888912095915937482771551788693348993573057307440484774879230687744384298163783077889454344134225138107463163884700895949578193912476050399941823408216603666957606437889338068092809635459191890124123490254492525042285256806077917273993215015146850334050404293211245035268971096166700533920831947595497096696297484488716874659760296980914246800475048600818699615208331309528984237813975553045295452328661040776740104726599196489840009912379282606931342364764903246485840982263257524812426947440970189006534248649460668974733113921236533041342442485582551636163053667907146177801835321938085020076105620824416794690336111850507982179488839090244621033788960775832274800455693838775730669804231938029721897916471493032733007339440373583736946807278485893087424626858218570414619971240198158368055166528207461551705792) else
    if u=1 then (85, 8718763303280862341617398958698735711920652461087054912774633257568444929804846675677782403513025929812742773991593341734786553111849203829376256844480183276748501653232405085612492891951062577023577066610399793713531988774271457100152074577579202073667154197250463461455997487193022050880176571855260374395359209520626152738622778036613537855626181728880410521443629960747262129026485477445688395017271561616464011185112840500491147864700927735298828694028876373119693945278063845670337533620605345225709095374606992577798845670199501479963640249687590697112626180308421090553576227188247176168887605753085247262801701727346440060261924287328740454677197726808798886817471827609196437719427601029117003390965818116839535778768508443970441643882900777083323857636849027790278830223512744187962) else
    if u=2 then (84, 6094892384261225216931675922094254844179894010374298006499357857619050879155590497845795456892851550860923241948285713769870189636802287795141331521703641651608281886069732257327667025103264847292405648840931309183004943481365262765332406801647057287417640699181276959906964281166896556604915886422183058468376153733881986050453780626820023910265308164164834546847040357328566266040534173593254702065275165506323307851497475317320174857938445206553445594031278565612547698480072999618250972970632156404127890261554008077335964322135113022475681701027034007285844604669880178476430174421104988075027237089033451266940743863434524437795038907540789126215706930066606154026758034930209697969666581495886089712572516198783064270178334643160988794660438216967361757400244029380740305612848) else
    (0,0)

  let p3 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (88, 261141406087785912827199225227750859828386954637846827186532907221435284147325954866130287166813007172282002034011841058884501188684041593375868838217475287176081134487766026372777193413340680183338152232456439741264711531081523551532724647996511484633986626416374287055132797682288752012560157619052584394360609733797272918720241078384055126064593332194299881222356378168069338370368411094044040938984608201420387164955240497244032056927041548578032594284347711868617983118384340287297600292754457539581169525281881827751882987819396631188728150201076198788457323185230475864389869348841715794193808677447564090426651788971600975355234863315952351289706049730412057835237280602483349102911183755824247248342874962760781718339337187060054519688440840692274689728481896943514533159595941481862720) else
    if u=1 then (84, 198517069065195550033306345256462635590499282835171396708608587892117367800921107426403936711761651664687020103360465220715714414658384883698460812547040245340887612401031081677931398105392525809672675060892336597545507559718041666529871971775801181537464737515961564294784514029427772940839176384957449580453284236124823576300817917105418107111625324646210937121059104606664627175034914229755661006007939908547286855429539006982437434774883143608264024255840240512034841356509443109382248362651284076932034178041591867506577044951495891886988327874934042143378916074465380477483495471520251645944528204714223562308601001233752288417212214027852789988787766939594741020616883008045149013054249054731503714645985404544635984260130552660091648616226881450588285) else
    if u=2 then (77, 121258883209309664484030107719414827603050840893987142222522568852654207829651159178370459885655392262428946971414789607530254505851132018851817911475125768406425125583097515946271833574380289974575559309817368837468513048705897197832462095070017497995160487132220426373257912265153257988089519042404841057295838383861004899350747721025649025241798847727618042842776360360321612439405210015246699189170606773752792146921832484249687737510494436651582100761430341458140969417250404507798072043623729227805913163197860513495937289471823564693062752286575974854343370644315010741031313326751603540857617646877117917524655236702550874336169415053409360057305296683804793179622427574020144345061234043) else
    if u=3 then (75, 97465304716047453774735730618895266520706531204013737093919707935435271691885635351085414116646999738173561376487549651124016972108597919371863416400298868623938630325372661561381411566487650582942661209823924837315466820899266491495826187100285825392282277202913058942113567455881267354468468038962008412292783311278939706901575211714389374865239287317160652679897372075049666301425680308517163787685956070079060202147590342227703137379231979256996357800377911306553659556105691550966671054922346762597293882559787038321115381505294820205060634057812754036152198814876804393988760692554565984682200348715455357756720353682510923545414279397914816124651851375498323943828814631) else
    (0,0)

  let p4 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (87, 1572689540967119481683634732815293612725237143198428952850398048805355256968585723623414844691639730480901016578672587317981653126561447232705261363189025507572191435797327002939764590811964408900027998243230712227117830269145376510047421157080748526250965562427939748892943581552287307639908967762293917789254488488745668758742589682742730699618452204200326951480536080917546900262100702698516394764718131698077052936430550752313153774487815393851466118427521663262140217474250150552264923075090730919956997585367853346291046861396320851996218127112500594465962179482800132731580545785231726033753137884112058970316072112411315150447180658270999061824504940787025853788157170327239673236943474402586439577853997649977105751066664474076179509203418523097197664) else
    if u=1 then (80, 125215700059601035641129372017141743039950885008466590144406380242001579491845626865613027338026395362293413389917215333699560032432387648012246197294009483623062056673451716783287343939604117366987802156368407661113668016095298408249639541103545318284449296294623443229089653987238673224854320258971766568179568207087564376708275639461737895409468731324520282935688372933741725019994908316681356909349452919326093195955191793786173147275643302048573538159500191791296362701347551603916508671532391788893725933843695475953442881665738377643004500120705704076717928944323793040044314876871304538011605204194241109170662102250633418341799365354478621599141231375085531718318604606653979668420111005262) else
    if u=2 then (74, 5080480120401411377439674027354147369541881529369728519204279961826098753252245391155838060775487326519678958850352296133327486574787412997468691993077047959953986973119370445006768035584976667795584347803323283109543091589276831261159731794183322192174122532523678425194890683169473259260918125772189592849684415866483012396810071436201210629000045941170302749250832379685710174700376108770076993347309186974432880549583833408566726076417683917147374561671693755947165461803271229237882763988717938168725224653001814376840101023127830757211720921817464815009677341943972855494175357053596718965118791863109729217660565997509139776359627976693342) else
    if u=3 then (73, 9978617628372534558806639606351891445040383088189973575968579445594040730011384944666987594479219123466052953747340164832936053471353000792438582453993043230633887328744268017039489462525891180808229347747823819643712401418199978375093300403014297242068526295437410280776196306597600441842492060935557318939913650305508245836061854464628381781916410361969979522592611375712405458821870812880451876617755106924985762106710999366270422856117830339101039260813889618161855466864449666244695580587236593278990006993459335045319167915711177128722983220519941171901427739446098745749040612241671577389353490959802493199044500267360798613373761) else
    if u=4 then (72, 30596871955240470774122516619689471084528934563010928586885433561801936964207892879987080314192492756475597667973475864052376610411036572249827149977908062621574032448645252947269195186657470758831328809527371719460382063665704608087235874204248150352853373855915898142296213573305380821378333890953970458774833848145382074326486656663256883356876281811756342095892756533376817649782762405414688382953836554059415256300583722380257287292071098006414490399490246000848220361539377952944235912287680357653902301631086976644198136358262900341668701357354013616960787654125205021092124867736123488333619480168743183544026929257558852) else
    (0,0)

  let p5 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (81, 27185663482796558549118470755062903267151531813183208661538038277971616834218376362811669618136543383898717581699659368966898908642581837069741181538554538522139118346504160751271779354772321342082782616836284809147219126459124215070910231800362449857322418137328073767593520207490532065051579723010382910029536532966213170931358881257423460423377284480313790180277926131237821312003178810115729971882022404309822245774666887006889865775326524268138153890650858947740451110830846362013451659707978992417225701716823401020466608372252467624015018367433945229821988419800252369615982172727476785045571393653767872122001448217994696509469008451019272560683909113218050180432661200518080) else
    if u=1 then (76, 19432258504402357363287564663974194320017168563943311313835473019988894075012727747748642154498208371514565193630189602410112145626976690648739741730886173154588204826295787904857833017604788322722808454050575321312319248860817261311741355754118918220065383772156412837871734792015118872732903994079001817832748490711062600762251715051749150380401412231783478550803888718637488130173745789979844034480476008585188333048650572939710412383305475358931034678191472888203063320160976395986265499737397403389545352515065360161177396802926066380052056434897899947876418871135139319620046446531559126810626393300663715080794191654382953071761019969) else
    if u=2 then (73, 1000987995260771780480047734152621551029143811379428149865584375402906763647415455099493662618010872930025266401570900557187099652404481169341115434982088471065179137579190037637320577837079122549888360702535221725718307025870689302579533916692631776659253250943805216712998204787480557247179153679241267885360606850038946377080972849414839618204337351430866892319516469121659935990016685707604358019449935902130537580375577978879973361678732609866423246696671476230990287863265059374914266027882091598775095421556629119127164210420896088788328391539846950220285488414813245619263466827645141989830131061990690247940) else
    if u=3 then (68, 760695560184345193609018387761465586484175484270593566379157819430380803925577958800598289041593227031421728793162895185994772555929510120485275505478456405235840191930592742334622175853084501190973304475639382103527426908405340116336268917426846147359794900807242335789043490717751645677155224954990779094104639157438342220895033899869876099289802361924321040617374078221803877915128406874821669110968659393991617110390150979384577738120889160044358589591657491599570224315097570102914541024824433543452741779922552215602441195722941984548031208847301060615319565510446959) else
    if u=4 then (63, 507431987188959672743640047959339401229872666495723874972214743989108957599711326025261868162714386663879031431730415535867231869093136289633455280383112573416160461086968543910080419996775058879342348151299771168177095998347764867805982648833459593841962139903579439159800885047019361231260612666960856697200668971346093925373029310705115081988077751421190379195557936765488836946085894445012255844744846935925276493280629136123595208040760017417557864421515817657944389367294422757213447033099736009120972522929872480812095880340) else
    if u=5 then (63, 255613364361184013796667894605500969413503005309612957991446522314278600385637233154160442912086677608261750411552723861212235020863473321819320485540945352375290054812522571603130304267789040932013962611898858166449473254757647548779093838314493757271897752289740365155553994657416704504075522775572207113266655861242013254707572259985922625318910742915832866202391297544098553976868378443315778387416383278372691058269923156498050766127921940766367324526171945374995998831267620386105094652592132670447849968257994304734423239630) else
    (0,0)

  let p6 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (82, 1511108280773670314474783899391859730154299566908716908257466292081554391448386711111603796495852203718704678233873118503763561436475517480829371461759724603924902948181850747471443576853104896009638889314051524853130695322337866841946980774243707445697289742683222416886559195722492970296363555167845820097115151955998839969161829985302292905742092793437740758085484726849322415112143884337063998060821583707319730151284911670048469010474116339814818605048029114889423677561433822469282904275487155563527424485654049571737967383730509353233784774123117684793601041801590964449538594636598765006879056994297079732771533807080708476923783866046224101223408269092695072) else
    if u=1 then (76, 258662458711978982578620310517542129219972571260234678231527043871727951155902762445719888329819493971223019802167828025462619567335009165398965614619316085986569161005080703341928056400520284799571988397461152714160867013430825944375188115943558890310184851067375358263079008743673937947988837602521661930532220658692991905533462461294566181739925905371450838159405903812809815033237138598119129803453666148944052674963796558275898014662462091793196782736446595315791368124700149745036364915108645299314536911847536150169647742178863636138331408389280194216022106996963032034544706188513422117113507345607134160645866) else
    if u=2 then (72, 795007198467081475217880794941286429168673515916325445892990404022084558548442076494628370410314344595365267000712637475613679909753547435895662065811008990677529337939624253723260354932154145465104125322283344008179171429168124069352927835136572094978973331365811162402440709976958152371025691963857711392126711512830805664218043338787807720429342301757509625747632750487934890042606939485777394522017792208524607744756981442307939043690682055682086644646096006770037035507370905484938353983641698177335744126804856924415425162807776328631499869243070383987000959218308928928478497206) else
    if u=3 then (67, 18661450795591052599642151094421617166496503191941597006685931895803711172394444928871923782422859109816339221737966910213358339578520302807412773164577190931318887731479599393323792590374795809610691814666139358546277995903718629603428843386116214295082671045581117013233698871930338983980660212626302821917836697322764154684266835261029861622892588754246923603567247350712299591040387259466413060732113689585547499476322977485513480522743170330723060338788944668095362592684786865103927611029936409596359724276606818970595331635729604454319367) else
    if u=4 then (65, 965593507984995726324349768454962860188314063104605519487452684862823742732652932660814708005393920558201135204824255318878616106307641482439857492790969656519421531480551165385078671237762814754023561746989149037412368444621017875698418423599128871779004720610247131875251905757423092009585159321788614492118620661263409743538277504703906831173115619472430874918221699632060467321468459331315132407638017860826822805362965870562107171027616091323121267306380435487788051175687245102837095477952124357159104326366925055809475262) else
    if u=5 then (61, 3453917260197247118782566880707002182791191780410521798560461616846960599805662026516699222997081086999875021401704810202090538757371157249900046312755865208410846321719885632307082239486105431923238612203965173813543172604758933320816384130639329390139712632166373669608896025964057166178317023624291944439729398107319766731720048991829352619345901344184687397490389681944891143187971977894210777990971027975192536746345716243659368763746980855481589424079289093975306060319161777283906068116527) else
    if u=6 then (63, 85584478864944346138125676894025321144076035437920368611465413747588196764973892894481676179467786225624865499753352369209306400209144823387443249595048113874145840597160411908059853401297434279577848260526430619132927566965366675138878778769119722259577799513723482474385828000147520246251460193137449780979826367247764378879121158195718964075108792455952977061715864292668775269535384436426576471484040973867429036546058080226169707963586148887040264066085175321627546092762204569121583111068734243694092784322) else
    (0,0)

  let p7 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (78, 15407668940444580247923888198636935433720635829290205668415779870778768954797182068710523895887022742275886329586123563093970479143605139803465767910628700205988266874728697181982617066339280742700869651921794124853812982114972065474704021497921126573805587927410450391468326086089818712424630387416541748642971581248032525834033733097586652596596305126220363414997260248919295754312710939945932740442454930916759277921213482793055075005545103966375075470407381186938448795777177715348106383457586875912714415807595644141399483823704568463541271804519599430451994888342725038566921701086033309442800393086477920) else
    if u=1 then (72, 168987855149454618615908225474761293029040966657569620528460884078741929024931889176444949223935188334790094668095688199069220006710565526865506379456321291933365708334488875576046550757658735143853931784264255226718280600350322173870884035006241002155167183835846104117690775043366164276011979153841131730534381315411217300246220571143113169338633962740063264057307987301806770505022291412040562206380773736827781623226745898227831702143510581252271851322367813683192250138578993560175607775662369378475603102236566656872394890136783200043719360672308639504456773) else
    if u=2 then (68, 8309878308310048816778482916167784704745248409467261673748392149137257144590245469249866444435139520130632259142622302185825146486835170711601732637710398807046638803997101024559072606531850606413176760246777984070581129356512534865582243042309925126667369409061087764291503128338021369866584986672499910836903096743875763882999719607956935061991566205796737347402562287509042628422042474790866961679236181087251738267027318429158275569886955214095868693926227926857663510781176015789013940464422765915267062444962281867703098703528) else
    if u=3 then (67, 124080692956188604161359135107696322092320580161551974322373740335642865424710631080981555952523898895746957431821889178161654553526880838143511897699935522614719557965512744639346202293301055573459825289498204532150250881494502544150299750538314777283602145906622022713290244253991851615352395892748845669960622610103232509967562411085686975036385251346635995033633390617611893119197028330601687950096390641103664785261128843552532119465432376742573133991215766942262030738705244707397711873269926900254201272136082901155431) else
    if u=4 then (61, 1343654967275991849154334197127694314467112449864257970235911290902797426721201310669506990988807196720750573732775136731139871390850549956505770302517596134785720296404433171782114620296783064145975549615864353657954155138315694729118362564586970635691113358391506728680955543253624829603270662146487990238479372861197775044545411243969514988398758808059997947971702893658142279466360812283946200178955349101939202959124624938393674540109549863737419608843228438223648149379893) else
    if u=5 then (60, 20394199427172189618101293092136314191108327260885152160487259742668482316123384394636929539512065653545690026484113591544769888140790227169919847687878493609479780700235242799219712093204852429592136406150499014258225255075036961878899382707143021701613204192378152838046918447328018056468994791667023244795064483154780208315701698622827514378921333163636680212627571124898002678696118557159345369840871677207782970690425822074961274163376879809297866471681038963913463) else
    if u=6 then (55, 12117496878596864298251381826074595875250397265175963799770849967172531873141510835712191808435061865608516992547305722930524617047300577502896476735874787675871201347988276823363467497300059533388275844437782077116608645699803779897946907877454577864949349136341394520063848712414566009458595119987403359935366362570758492647603875956285043331701693369972113318680845091789375727103437251561851241512795051020776291562933763636246) else
    if u=7 then (56, 441065442822617235911857574828522194662347648877263158732995302991085916210085995082778841502505783526693651269773177684804985659817041553793118807751462813795526644222669053411097463342379097459229019864396201153679143802751161105945455375944013699277064315362524896515323712986712590132487324394408702471224814174749909195876794331133708093798673574447811544817114823638692873034133183940510120067541401483085685792646094393723498257543) else
    (0,0)

  let p8 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (80, 57403927989143226456632795189507148489138392900987668277602352998912504967844133328415974176425872225682901861356790875157231402607546252237779083506679982214458567856128673593924462081708855107737431392277460797921754620007306157909358857725726539703793306657387022409692181536736622220924778497407824870562932751554582679327039412898008533660478834569555846916552416977950174733247949267547383870437200917297794599448751471346138759790815908241522682392366434912803210170328654479148076029293523247041144406087488636869411355081843488563332598871678684031229688038180303324909554425575887851988210976) else
    if u=1 then (73, 1198645381153340578287324440149275203150279510922537073281401299580344930003953271905258013989073409488226802024299178677119046348836141953728402870513801144466035547530688745972457010149020917784481825391928924931036072268483647846199174528846453174532131310747589271387158294082805759464586034686507021397177844132285677225856417651880303834641512559891433720091723547169247493159443640032436542292418555560427334000881882658355162849439630579937654499824999542221449033680294443505289141264279038142751084887613296746106903614723613610077758103822) else
    if u=2 then (69, 945657538553259288255433916365754295126089493166486923843268880104762890244929749300352116576154840972502829302763368897607654748505245977528948317427883805683993594850151416468413320119452128428613472409026560313713537913182001537345971117369661658685988640947594463573288206478739633155159366886190739185930302613525112202868725301163144433958179316787276862801670504390259762544589141498766054060688585028768433977809741994559997222240401046363436625998764737256864774019909993930677461314241115312015499453829741558) else
    if u=3 then (65, 746598236298247806542811869190470913528932415763270784896735199218839358121248131085365836294310253599737027376993912629471019869950626331168884091490176053675282504456580188232147052746738318363744365117323403570864701753231132626094191608243679368035998913653856159407391485892977520806525913960054670609861794508495255819157654844527543425096124523461706647482788052962769927307342019414512909090928258181735197063682129961149515341633786198852454495478111234688460525318624997900531741) else
    if u=4 then (62, 19601860523192635558441358008575404459817500067003320720078643515297569685215479222569717882688063838241358829238875594558673875777039404703896064418377134824615623574347050737588994233465779924302030926599654159275338214007178549077812914304878854423505815782114790256933201080465998371449982129828621063790897805618197613308289535649843017350127981116249273087045709751925791046798757837587463420104851569509793380169546798541280601961095936259555415254442911129220) else
    if u=5 then (58, 16277781779878790277053690541142649896613428045052457489168471797345549252005809349523346545474120148978132121495067080669605402068164264509948097185023959242153527555187873838051694572426232457481669137946111487797531300452494182504132558214491883351715845763174746504803860956890287164526152682349059589290288666563312757177549520231183871957005488118594525632333051452234406439124699000564179604067527905724019232927400539880350055733) else
    if u=6 then (58, 14111364779418364179365126882552881347043703558964722738540384092243242183018947244679764260413256416335272573663885920467632452845257912895567147686676090267684500471671651073770725554938360435010936170825358424687633936149699024692660943286672550612093868840991866165166494698150625029778025771734420068331831658165790499060767258350369909959287553971195473659288257672091910759484909222584606703335261802438055324193902736229588317974) else
    if u=7 then (57, 517419456785545918861067989254420662321002935076770118755684517948428130230521718347204005540166443377490957932655727769179871174589865362022633981088828752811123223695051222042043752099344706283097091774182945266924398868701545373038087047538204353579214820206019065030373770335551293592347893097001006357146534626695724430147259637525239192413991824633278569187261854706395925441388622714321124595873264920439753716681523328236) else
    if u=8 then (55, 629790258389038834132447812252148134091783205897939117162307533537151072759171923701575947676003662273215155725034130642340649648552775725372336598796696543275778587316970844086483438916777047950870554799270871867164587466796335735188554724070805612277476092326850939713134829067172097310443061464822104887495287335561630406037800318731542512727731948680486165871920592794982808848935495552219240132688423224317864) else
    (0,0)

  let p9 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (74, 2129542851447635106452384625898021589148224080642222552137319296496542452721584560007704384502629022588412594928930501804869120208565068244477530541506184417854084631677301194143381006745406435770735657013581962615834530293172233213568400590738165453607022899530362795253175206228666016314088453610975552451325359089356973217352027080718215172384919994737152733014415469728311983957230094479213807708266672918037006945301849784710108842620963196972452339835917061858192390700902018251501212580467453718493588000629185890690379368134240) else
    if u=1 then (70, 26874831276194988336132718431085131114326094610264164169095790385995345807839272071616346169622882534544531970627163052653524485398978627482977845945258246896430675593564850453111629256441235197894635458382081958014066113868860036780383664181657160925703117345991101280465014350528338744953139178564156737532255320477281693316424275267045149429534058474610160238669003378997167687336869881441617059510795205003482773051836570697542201237461806589591109864112742402040489732147464552044750378010815380249250) else
    if u=2 then (66, 339198212115889081030388569744337329666883005561509238248736226221255190796473634668318023634218769914478147641973086089499121367227846949300146640502714894663828135139302233700435208096729821372287556151975429432540503051613087428358756900847960274960800047389736438350888768852250208572547824878512128995194841279754618740404187812950979628181274988681530155056342641692553148948748254197033735640541947653375589612833999785022239144012448524416877103458911146395748916278660) else
    if u=3 then (63, 71832075862955693839929862012248615470231621933915904569926291633069297874309779175711376170742385178441823030505870859258832986172353661530928510013530080408234786592787622416598104258999072270908790606584632887797978580568534807352142030392278994432218067142687058193388016132741484687638133420235471766472832160482652052952336890235067462232926643690456435279031959347780957575064904524194615090420559490566062047421570862458078746326267511499434345135) else
    if u=4 then (58, 54050266929332815226194512245799768033313519745481095742586348671392290757199436311012527147695447349208440684557816846719588137097738108248142123611137809733658516293008661560039662276373453335067903987252553566351568552894750424980561702063913442514450762294105244163523584561339046377584762328254173514725323785492232944691025709303451804926144427640135696294875944477676486964662363301538376939908249967730553119620) else
    if u=5 then (58, 54043203571772411926965174589648708979663996642093424540528418398421441506147846805373512064663988972062096875686169459758309583471827594138411610947049173924057724850516366607694109381947948364409839152408765076016209285473229654337534306936915723522085260464639874057878962354004183328146245891542177723014417159993183689885782623213752376607636129288457987791701209867959571891897431633382475222499037603366285068555) else
    if u=6 then (54, 680690027058540931501934505290070921010088600249204582989529887410207137196839195235241381593031366682818983609356486992577041028521229778809726825689689672740959775459089096744712802240017507410189195303649029758366514122173196284563864568143329028101583886605199259474209394708786789394358698972681189326534497810832140976657192765164979261420677496642629321069324321775354834899335921190) else
    if u=7 then (56, 191958719924805600690725306040503729777721521791033883877120787468339728628863969482802507828512516039085751420879200692468070150394601774656234267409692330381485222340023515416825160011181910999639307983041329394117274037715189322795926726584684847537266369016854361248764961582328652532085033922755387386871300847890109383565472574152475414102863935296990026981848169706680500778350367929090906343500162) else
    if u=8 then (52, 2428820933506201343971380518395439731165537995721481346707402688029206529659331978903907680981803851291984525602232269095073204385578088653496082690974406541749306911101561307947566180614662609019280317355792637760305277631334810837218346270372378742123028498373968479560076915603545923294468040671419733444291184162327999831310998786009007559619964197434752588267967013314704) else
    (0,0)

  let p10 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (73, 13437749110355734796090066554558520323170960317694622537667924336374442739679740844656052748940846526328220921904083125792892498481787902370582236720746633251313005143731045756427948420954640314809611760911099090572258690453543427028966623565046216988326935469769767279837277818030416281370166433475072191442853829352673575489099973080914072875551329832891456615312389216608704268262030922932765023580966822674869742571985982527445918107050975552132503293481076918799888912373819351636101633638296509871072) else
    if u=1 then (69, 2713737749681006647254748314881942996262182392365053695983610998952275091391301399744250372190956325406104636719402698733529452395315848790408758169694235511367431091412864848344207432398935905690986502190889402903542710905718526356372861531708166221287304345570468020298042543506364895544537455859768636509155110712750356452489561699280297599743898683964787481995738761753662188676945553145842146126811779323998163763719545798461059974425189396082852232171878107919027066722367) else
    if u=2 then (65, 548054168150059776326513318134857360900437382645862583883033541344922815352222743133866095298458009063796534938643403494001672419142162377002127845480984188936977248681082362317842259348512122129879511546567361230550988901741565211274312687308685315275891700386864607859080528120663244596509859794135203025076115021668321638187651782032688572398867580540962229494508231658416948148313046549142410761581127684213583949304182752888904916514322465531362) else
    if u=3 then (60, 13195114844013269571224643388666183691736643336866111049285476723613985931717852778659366378398017310906332283529110750591326062998393395023488412031820251141491173543025312432016664679974927009119542561273741757162985614743011470080224737043401114373290482866060181595916397872292211319163802960975043386402502894672807442868021757509499860417155571339384090937958770928334131275794381093958405155115942961031393384) else
    if u=4 then (56, 2664343899541946487668488432001657431652536369238848572686475793388530094443024638374144752189221021961177328800349406518643291063036036691526160358696377052811649918470018821788558860203969313129341064169535455313672787936779014260806692118887414441142013815983977427514224284651496640520891354107176685263677729084107311580148858028028387249595759875629277955720693703370318003489217944) else
    if u=5 then (54, 37832642893466334128905813675321812941248179754574423290676961005068610005500938679063420117969552864670290445374412841370903060807797974699564747101469215206192635656907170589949222474444745030528141831571462935062544092348679140105322312897244124596914731550675552697582573783392693124650523674514915931692535018193122131637683794316923564272409192298530136178523507597772) else
    if u=6 then (53, 4528696027776746193569783774082915379672913853499396309824714843781054105395005060459798110220242338142133321177628785358134454316344023358810404836218004974576179580255113969657411065139320920130743491548886834713658887653258599770880652573496102812415423188498630025619112793474637212748128998447593516332390393496229352270412879760057963451697071371788216242931772) else
    if u=7 then (51, 63341226703618235791120850507777174995010313781471971466629453412739523918947258904673424753749098072052183111568287723911319676712604793196059136047118541477537902020337043542978590046614075452172501141595518150653995189655321348088861745620414448925392451824387742639699767656134582770871948489811282922206234778523388040139001018806543490590170985997) else
    if u=8 then (52, 530551732848719284840026712779952305933316311400666810788417613231994419794289508181309492343668146743483212436337238615099007689237329016886761854421228883786119906175739285313086431756886878189471826491696316460956927721555782449548980084613294865836098893833553027553131842957488794974154126019679937947687445689601141506673246550562077101669066532987191960) else
    (0,0)

  let p11 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (71, 80873854987926792254924822035990785030316131210818963933462073962464367808629676157896619143641020687317363600353880051177659167490494034235373074555734166626669111978890892338839373409293159993484068632369580511098759986025505633229916850242994756769050536151362733686369345547586659478636090099525492012353479758836943303157193448385867985534200644047032905348971704410252471116553479825713050406083338704168584149404786942699026253253414739453948341408064108378137376) else
    if u=1 then (69, 4597357783579680342474914670193274646257643172277610947062024616987324425446867730615611892581848836490385315969995774805329789967279277944224236291473691599332595119819463872441212030780301062780087144912650102831495518987728760015191289995912643635694431268588140260795144386351842528041903584878493069403558762920668684012827218934038174707939235946416797523409597104510575094669185080886237524223237963830474710672269162523288341317511376233093490160003) else
    if u=2 then (62, 201357445220519883231072097422990157533299038841439023633790941954880427490169224303256073908172671332526388123012059261017062858474382605713697390465280865470507372708884255485352897822074006513336795490307828781890785931966560426421176383364636330960100182119510385375430354019825037915759492903172507793093059176084244006730239004070252931019376042015354556443662890840068268768805143527102768850560656798560) else
    if u=3 then (60, 11443680736474625367720423692465077412088062457874002888315151114516071277270304640972922523167523380428640461313729060464237134367289389506484979612342825300303388779545645238075122583279274481287609447796853227709346648479684875125517571908034597701563954988212862109191463707447295388877295425543695500759123966474992062190173758073386401762366878650457076493811844776299256868442928084106744191) else
    if u=4 then (55, 8816314605425673146859909710339271684713410357960249245380155621979468364075468379823783122451990024007535998742878318113778108421619364893574367925728061126536055690404996153103513294904715849946909272165925887558366071131175857646514094790839137063703864712223444271481741069040807078797717861364086303468743364707617098963297444859221508808268479566346348993796) else
    if u=5 then (56, 36976008163728365152196578412914086420142276980649335281983405113021046933096367834100747362118213015873740110306041623281469338540965484849756119939381322049907067016359997121850043108717237762669685256157770208397277766356918333132309067749913925510892888331362667611675834074146336764982206096633363200269664134689798243833497199271947325748005545950224205083466829701) else
    if u=6 then (53, 501216428568204740872065173794923400583286217358604413596473434993004730161808471161698370890072892550309184421165243444396904815931005397278231462207999479720815755618995942630363278017101861360481019327100942313787063364586898319812921538769745435973175916021830376683787708494796042290623955477463361823941888007561419674931842117549058510379099378) else
    if u=7 then (54, 2101877566450986184459716084557879254201150693388045003536326268818868564082540758438436523306426978402551177190806813175996702344702489545851710733238545572901931828140342176586607430243196026854730767563870942313731716215422690001740603082296068489463351898172252263295976011825288724019086260788432147850687103725083552992768548330551999584338296776145820) else
    if u=8 then (52, 119539240917000970680446515070158777500687346759749679569395198637515660804567419504771858686200500155163765320721167235264093767962571978632351748158198507015909204628198786413783558215834813546919030204788219248090580252318138286986489994289371373439285333371893458962644455715975592092706589518616651160955044354098520778672274548253616523320) else
    (0,0)

  let p12 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (69, 7788239139227987346357557568939727073747974370669298868500507041870209831655341743402482090926789672557387362292964916277590044393676003780182268868764862723505894052685705582052169000732272267173485494811869766219196257912454223142446423892097106090135314903106715649391035181684118122125669751845908124682515113781761424354364609324199183668517217757585818241190651060040182531039726145796359724740006024033050618557737794716352203456) else
    if u=1 then (66, 844401562293316928000621516163695572547279618039472206711974292157837679197830268468091826864474264558300782563142083693248615426711882718863267374485861184548171429436490606391503402484724138783186811940011225703038845216846771863814039930245219336117333183755795711492358969550559965836007710859469671101551963095709496084864754137020382937026406964921475297548728087831261157769317277161657943131856033691293239382) else
    if u=2 then (64, 191985175456323871424905887923302882348122409415850391484343864840380324770208912226863714094745078019269128931208234985766167031583536513668507569021937662983333502536289927218934598994808893168901889740225813355552075980540463678238971212644910061111221784623520334214686598245009071238052655402657848600710741526327124684795713557669650100016712153836827166555130604453783236135251781253972082458360968) else
    if u=3 then (56, 513633527620299280227848161048652787738835044157873659902462849491568691140419020232784260748099950424080326769998496586655179817078399289525643622002173575496381159317326796933022181826353094250052269920417690089597399729610952386179674246503195030060063086325464999758388750493588831691840494014337807324116489792487674143421778478975826683529402384823) else
    if u=4 then (55, 244718597228123197422251854443980890590089505206200078249752183126586263401483264463426597689256145436339587087026898338922322386770480270380765752396929241134083129513393606975386162107472664524550880541099632791722830471223849115380657983226273005559611645529755476516550443023076647184234954065815158662857219551787824327021401349316396385613764) else
    if u=5 then (51, 12650120323339376528118817762013011432957815789384134171091187702548359936409586536239195350248827017496951234979879456963333336909836340447717292859429032861299231211862123989476389710509103986114984592983856505722866516919193276884521222828752600748487529738568689689692620311322038736779884592460689529374308967791137224) else
    if u=6 then (51, 12648170834814123621518861183971604984166023064995693985492949895813224516704448978120778385087856703248532394006253491351045796607257564229034232483919376544286077105690646298675272097279934311537675078565101699482615774009801706073935746907090783892876249514878197049991145665906655918802389042457303422231611763706351624) else
    if u=7 then (50, 6032295039044702428831723089329185436265843892592860668778654541162547757038214923328097642810092002321177375574019282018565941515190745481047183200141372655333919389537616718727970037830614520336165169972089784553238135699598161277734536607209301820693414247588627000318755529312115368717770009690418596581313651187) else
    if u=8 then (53, 55624141184957081065479505533165393586179530901163035375532147317028476619125455471797067653294791894635167837952102302369451274262154401055108966146292248597172030285146730650495207820171454579939387723499486409670528861067968013118252353369251205149239058662389679979733654914690559070053002997868254982873648452046501594119057608392) else
    (0,0)

  let p13 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (70, 13834621303795792382164637111396461387617771913546673918771178468522128209691573438564653910801592526915910693462716246951088203978019985366465112104000490772367236518222316526204565879365333578895111223700215386833450760564349347390594314135841335984365675650845483607957049934767281641687973084262923589270469569118847707517315657258936098192962983833604782115522716213987013030331508085759992851776363738976427409076000) else
    if u=1 then (65, 10912687725708736603552595875529470791431404839036461128116623760036051744240550140659694093282354530466270895079842707473010200882207343703981570993258398373843192903347837337075151978905558441098703347088244802351660572563847784837626092611395720279540492685986472578295991098110975695203209458769139482231942214247843583339351581385639481320827630521349245793447072770888550414463848426875) else
    if u=2 then (59, 8214177426299977959230279077354993072968964847385547872535808227793113601062826631906191944239038888557589221963095775610900152563297197901640980500507191805544077129932252052715480171769372677385201924912300225665855747177069644121424186762591274915305529377602942849491758661249470633803331485311292055690459645288581437054999205331166017144703037469500) else
    if u=3 then (60, 8609227804084941701008773247129829075990038069170115713875297969185179395148883148031392414831699202436960821116227189742556371414954501376726719280625716556133475395766102671336491533735264837433767348317590574263251955737210547243664737625038664892351986646029761474655257142403091589343866648229563140470726986700764555962419693847125424868365111448744376985) else
    if u=4 then (53, 6176539347345978629592313139040913902406612037908309371490303638994833813745411198201196953180879507966837635031452236941483736548607974639710872760213035993329042864135616904097145132523048361386760796119002881297360211052882905812220183963165952715878162422727591910580609444943649877147583828034747533765873567826880) else
    if u=5 then (55, 6791500231244238448139123307270540855387415569971670165282959778677562324306684329832386863504830422759818377736338724194888160775385522528653679000193385248377712806363619963607434189936715431470957866916360894078756090565463478812372505710727541943882459120419655002180203660356671428890948228821082278180682130691270560532959900) else
    if u=6 then (51, 5618183971946266172203736896256346464940953216739780798782503841884143197635095981585719344776099146946998239898937407024225203679605566438146153465055029743805549702749901083258552605469025016264102312608526121785640498668615938329355301908962970942995735627034976813896630008482843893024458428289943418300) else
    if u=7 then (53, 6176867951093114350869325119970224043951496046615862318010541013068027007520366910006816473289398249229984009951845934304511569784077404107248260244239816713323159821309752174380191535720423005512400592755984418328506599685602635739830364089138042346758371146608860380150178731047098603293555258645601392203741521681925) else
    if u=8 then (52, 5890760231770977347480214144221285736163151029355883702263647681898564807222198604747176179297437372718881637142892645073714892416040179362468499478132566214789645983407347601453889510191585694049186300132660862591211686140485957419339659633714776935016264405519099016276591145737509546104325851726096984270192392) else
    (0,0)

  let p14 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (68, 42629833488558184489910828818093937988344708636109259932885787527547311994431655908244838153850683365275778197142568264052668433781906773575022979224353842595329989399833714118011475950507612360643573017795909215978208821339461242859562085331780644019440367518533036471204242509060559743349999852434289889311710529160632055163964137421783408420877035911798375635908907689079823743330379072) else
    if u=1 then (62, 2052567767314277415794890642190983542424227046672621338717568382531073287821472999858638364079007382832719749174000717392293542319384978005866357664569189224772725503912861873025761889691536993666265163192084144185281235640554184524952166850434596753743280223599860414560090796960604204901702881909413718017124055611433820094545024136215219283976042956637) else
    if u=2 then (62, 2052617066999319143243524402027450909386506671490308584845882077479698226239902922252386941412145041739930081499716639440695487381711825250980770849775850312827159572003819964514772183979799827618348197832597986317756186598865462649568301963474425956194513031793549005281343320503658145323080624592405307598803591981895670243434095194353487590870851634062) else
    if u=3 then (57, 51796757103568591545359737224583050139765486438152148087888346898371662341303527203859737311738756655002209292990462669046085481378878180451869721927299961326851259720963773425487261242119663480449292079493534210259175266092490095896990622818006685008570449331165436378286311878046328851938171890225955632756156745411443413717) else
    if u=4 then (53, 685758467447273905691907863627061867182326811088003530716424785475871239638046775858934593941473795641675874701428805493167909242952617595637153095065597647533506516846593110253519535779607423760016932626450662226413360440157410293328230008812393244473304124102868014945646066636505348669527399620811832) else
    if u=5 then (51, 2494730329320620349761455186040081683113832308954128117760750133934950999675834321352174737211851025357844752168082657852341017265042986178506310562195553870126149907995341162586576674295688461478827900486443704461598596026361416417856312400558230043792202946404485067742324196615160394883687) else
    if u=6 then (53, 685761305672678856357281301979950601209407323001408394035666211643930435483628024860792959858419883256749952020004357746907936287530379083744980818265311704123796274658712653534032783064762386996738197643427945184940595901875980607650490201476077853804243738531212697046534423357531917676347299567310662) else
    if u=7 then (50, 4758540635776333167448383784628666766263123007693845588673539803156262217465028904734347354099326194951745492170205400931964563533490314839512478372153671890994832962549811903632533618523309150964187618389779533460632407959831826733624947285243705330340314996451364388521405373763067512) else
    if u=8 then (52, 1308087269560637858656527499919537038086466389188460187270469757695789768856372651220837159004768817404320924872858544056018500215279950202136638331981483783614961411980956567973150685473557375246746576831260139952078921010823975698546697157728704986273876264356750046105658217515357962258989648672) else
    (0,0)

  let p15 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (70, 9925850244241194218905742901225020542241310562970008217342892383438440759793858101848937630775421240860504781071352449314498866540369856599877361202326192835741985452540674023327051186131437477198152306578702020662632028461917605730859686561066214283628790483919261392083747952319694997247478169658558674098887619399886986395165581697494333855887757657632226190694859066515148000) else
    if u=1 then (68, 144439486745739833159500362258069020204793313102907920480764823065215215677596817274799198068999187798798524039143857961982099640583716358952346422746738454356221700003296650898422861311022628336403715586750711025664806514943469910229585643433518343183218301919694657370517508878128853931087767203894175042083516593023913887291257497541284231498896952442951058226433899) else
    if u=2 then (60, 6476830275600275125193074569801943517525030191747948187604557932190102475127048246344216002393147182379294027465754821085834577664817770132364242619243550140864747387581396651999466411823672151217606812512174049503322781239097087994340218486791697138288828275387420460446516045833797136294850394346036216643954548511392628834) else
    if u=3 then (57, 359523792300010133793525327082224702742536182562147698761445380082126572277395282248130046013783409945334464911628934146046114026042709664688103521024593277544942548738988036860874021992361826557941547493849500544908974820269261024892874951047680257852395703062453376135168608724463466069470021991695673610288) else
    if u=4 then (57, 359538243241244916251528626418527886594822801235981223021316792866166197893318648429831395453507386759672853579999763161306858334097639569619983587566077531206113137783435019915544624046026396080113461754698281471559846204427522673940711891476740812147382494115351276760145607803432024866128507467175555996348) else
    if u=5 then (56, 1371526543684597391956959745166001179001465944213842381976182421784793451488290950974479101691639956006996345606007409898644599314657210904482129069359671952184505452622791124436615481929172759612988303016267743369406911110779750066454834407209752780155594439916461907718451944449351025989911851347051489) else
    if u=6 then (53, 76135497145776335573093300074395137925443589027368478904811137301444765349244329162248748488583636457930869199276641591862417368965782283584901090125414648807100796055904896530223128411362967274523878494027618247246993754272282313493634019567032578001820567080047731642977838001220265348) else
    if u=7 then (53, 76134968391344101410304172153398125767854631378304324404163895777836076206535234634916030628725836487157225671657046911092724946901572791852859130023671788877499584501407593208649609616091362480815852096633893920095386095308908524045705376861637475530887291187900321103279677423633597523) else
    if u=8 then (52, 290445746645735819018624987197536350822786605705397921743317940316426658260453835707317947402314320753409086377559948834657104975498018925470411828981380584228672713761508292247921458091479026330091832144607892436405050512089113537946430228492051424187300549320934213868987502283232) else
    (0,0)

  let p16 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (75, 325247099651685079812411301235657931001590827235573237489690056911152851389147253593670916407366481134058204615664524349880165540615689774935569609827546799585088328997089063389277627747971965765761271695867448234496877678756020966194051769259776597720674338409770165587674833122176715483718852357027579325039256549004662081721534073197118611980217874093850686745620565497644542242784) else
    if u=1 then (71, 1101984526602589169367941321323791616169963902742075730176472339240478092094016655868425113517323694012094248381530061832068655500573124415546487420877173003240296376265256469645577453306258968815894871705174879259287369633537303586699938074494087110462046101734031925201148979751559556371924191778206785901448035261428350348200275951632381405569300301732449018174) else
    if u=2 then (67, 3733633269224268606360839593691250707848932437834556636471922075859102884955519393247312416259038717766225499317058514549562230312943971263503184750999713558570536008776934089771496303741996397317454438853035245306166985136737235354771181473667381360779223978546467677696274713466444005410293699072069920866439733345679005916712197245551477044) else
    if u=3 then (63, 12651172671509178612653367759886636027631049945705438818155025858705951897282431264107534748445517361260987519853459939596886925641900706447851465463796469387166946668625909456520998346143240971337617006191159353019799929958008539569235288648926800224542107148202075448813207234735761155622117527665501560290918716411772019) else
    if u=4 then (58, 326750991321130351370250901078021930137560957730575050586792918608749232755228590713407753173703345534170262084544548164662226976177668319057009017217373132361799941780209014785986859576282995092559312450717501545325543055982058736761949864671282964549537074014193539119098765413307890256480046592) else
    if u=5 then (56, 19051172428083258312947067167890508003534657892868438979749071604007728963934940113852955024572106323761490078963439124759065939782930686392299987974800471102676385323603969153109885768995407744003000852995581690618749171304473386391703873063062805248832015769036459830378652467838378531) else
    if u=6 then (57, 2493773972629192102200909946177057067066609578169038774318314295134765474202455181709828332437333051871498968188706120463474604070244638475246925404587159515007988400327306514462826643397125239831712677631733575150351166947037561544688895623672981929625686779995321874855656534719657621056526) else
    if u=7 then (57, 2496173992519204994479309978719141590711413009109040723039264112419374124939674165928950175570368031688107552084992118451096931778379136328824200037494169218370068842525555872425880370722147600164785099679019697123118566513584980706530040618444321009438306113889605242256126655685157557068116) else
    if u=8 then (57, 2492893438893456033123335325156793937488239363816860138560977408104392256414588554487880869320867218645586096259811645218825753532354828060731947562160616867766934637915213950268299801592907324479795422166453921782753576095290239888585634541876162220727243316848462774057366137370735507637792) else
    if u=9 then (56, 19066519051714399273701497471176502974457364572714342908446078204479286475494774054647676481376551573910406432661163401774247230257613850991062540996478494810900364409576850285603282982223799366954345235285500623648366450115931034424321464654236921359527521958212666983799781691937666656) else
    if u=10 then (55, 144692543092637171219584144531183875962835078872866304422477342072583144962534693976020746917197648540290720604952430537848211327594048688022229534688187684401413806261658458465495808147787067120689293199329762002714626938241840557073533309833924949418150603042634056437569390521584) else
    if u=11 then (55, 145685081773849007376399935498538146578725753475805174208921020048983909119635660659574898832162997754145219785425560934754550130162363651079629738032947430238102487272389991560393522539420478050016796881691522418254577646170900068663734238751071573190264463214973509166605218748304) else
    if u=12 then (55, 145051841010961388464887757981178374771553498054682240748730478331668060112033388055924739858918888446612391229174349591400219176432286850233604432608225356056118945090359639150346726157661762064633553373227924680137867911373821703623735388077382811672894565062513987668313748039664) else
    if u=13 then (55, 145387623748992557632323751143403301472173445657498198820940151726947116851942277906488777783294569535835736838380529844400057996195251503470216815573999183088509657796455968156521614453769900670244946355210706081884318993502893137920025826860460202381474701947988462550629334317424) else
    if u=14 then (55, 144329420157887944151560743034059217591845876745679743272806779638028863508441228015223382624836338559355078362669780790996724598659870668834817140269361352075009317639333991693986439994681645001938595245727221108197120431668269470727196686291703325569218570301596991265300753709824) else
    if u=15 then (56, 19534070243801266593888544178290818460802936734939753305055355468703349487118462478363876004360823885388495524197039229894751363205095441350142767976172513116454968275019506361759384622833758948706255198986304590229516744781655989674211505578511589926069680664340374821330409364162782416) else
    if u=16 then (57, 2494800386918399781654131990277534358178570274704783567344333637346730740868426301553375087310732973752481663199284255997771508895777074468320619839591629427672515842570525183726475045832088404428906522317220520818888542112310872953340947915014343044125057188435586025319462932830089084597216) else
    (0,0)

  let p17 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (69, 108662292216019855276302697844933262504485558014272099156025862433177144512255768769824276962231053637039439560620099635473898217233304949072219787690854419508919563900475379769575939633991800034967133185089428472170731630435647999038815404375528607525369929561063647949029407056325356963641845888639397692789323804220770865958745440) else
    if u=1 then (65, 5890546367982041064516314493556053529505343159213595325688502678774311886726149828983166750581608727198151667879517820784288892088791656214584302395278345948251547955516560726399593618849877092919421933606173010617267482398503235189465483913484520355801839970191417359662977070373538540972397616028724390239622600) else
    if u=2 then (59, 74351805798954903135284634285216600780199292874005506612378258046842459000685625114350254322010483193885488531217105577933230140926600293541567624901173634000280509309708923391723011517947690848710107035621450123547829145441161929793006772371691493073302297748598880869801220250907530) else
    if u=3 then (58, 1134527271927947930931879740689171684608349563645557198910322003268030976534913285331587730460242460723837773680402218356254439695752860559857565510636075741360374165022382862338770373382465547760310883253330545125386487483268185421967452784984627175995607608614912408923425319105) else
    if u=4 then (57, 17311173672239575365825321799582793904040527232396655153750389383588247880970444269890643014572031678849482846914952307426351812599958549185636943807012423556950666785391744656863019006220672136624502086114068862536323805297859074142429252522426290415652443009668261342513120) else
    if u=5 then (55, 4030593699686874270847992095180231009817554990865530344215536580021693535255859219970609516357920953565659551900236298214137509207126031302507923902622379833857678876626552432506941132370822265834947891070929920949469143436590075051062067735974090082665325570994025) else
    if u=6 then (53, 938436750984474005100179173656069777315231320734371532608946302610671691643568803214675113773553653662100569364109725872356980518202461611978676726204960611425646452753568216790863188717497127746329459509543106106473774403639014906057629447294034502608930) else
    if u=7 then (51, 218500910034027573589940189173131882553175216179673772655359820760803094506857259981400170651669826987455280603240623099535023431058121824577424794957680809725064122899846287881489727089817836735100273650814091775508948018653537553490610758463220) else
    if u=8 then (54, 61500902527034297956842407726946440849013492131230200355670130088624835211754326404178144886939407156734571968845258115964875971905940637825294367338862995339955105056248356960202143116451180984405372333583864562224922664413661716811981993332279964199012228424) else
    (0,0)

  let p18 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (67, 171449876899742654546323600221632555899542265713697450695456058315272522465753347803972403190871089408643472745521953487025857956332224612432883411022831289461010277009061161994302568194188519658144059616642826535828807262920858737723129090359404508974321100851961140575915798592276203499270481411244192) else
    if u=1 then (64, 4872677739169020905367077420127004105095284802588325786709113004785787293409958108024956279646725310688336051756625542311915561378391937478461122871289809133479859844500186936454416450072305362394345127652478716001039702780540505295315185178414253353808729364770269468800591747252689377545) else
    if u=2 then (62, 4537983711297898939758009517075636465944954089056907119651632360121607974746132638519252402205134488288193789920793318080981692476001754129855797726927625644857367353750546478305591214300700575852455985772503143840041744230029171833242502366484386497874069386215741634206703525582) else
    if u=3 then (57, 120162507250363530743860971606595375333551683487079775034577297253118221842064749186066994283930227419392663479999430849206996000216178112784640612592042538502252506366174803541984976546416323842082588081233056827084679722180915210051492081066444205860856602) else
    if u=4 then (55, 111871005591919045510266124045793073873056383910315329683124258746024502759061063007316873161113249664669196025349307198413228667162706887087781085816462394907589474211472352666661117943828113399001014918429181552919397816245048966610028085394706452) else
    if u=5 then (56, 3665782918451920990682936558105317443030143051522880343778498684635482125867330319867467728780945120489967580402839805803413054906273668028621131786945890034329111555721909373346746052542106486501372530776852673258006859269999379907003997275242002321770) else
    if u=6 then (54, 3414033851584894483091146912042870867637845615652298404438207600328192513341283448116046072557439517789688239565029340831522129852988763606020012999597158409272839394553585307084949487496780260066776205493367751435212002800525254574830248823902) else
    if u=7 then (54, 3414019509555741445051227347777251132633116188510044569006674272398429977110212148385200322952631370262038238887123352561030695415011719300552430039900665089438039035618502625415053820119674263132830793154706241121686728261259529083517047797727) else
    if u=8 then (54, 3413962466583505057624498027538006345326185141984573688981619859659717391561419301455759022388856833484238846013281219744371570295270984585991474197005626573652720664061451407372650164729762785609672475321576936115630902905070334559166083091568) else
    (0,0)

  let p19 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (68, 19033230590622434593431053768301886984591961688969661220352882100355602190916966267491519497875487755767532108896880549754453292740693224910340066883884752796487680759254150612080436306853875465837032469670642306279516107730819301327588318437737581443780116200240740246795989383636176032) else
    if u=1 then (66, 70909156102885803133891604214194720385946904681929191742220303431596364583683356798690508170065805655611987246714044891065355261759438236546970346240909955534828822811127800365991979142381003172366023079218259120984880105451168295445579198295093487392788250852399148660235781135) else
    if u=2 then (60, 3664938843750246585360513541196623824309501999181779544153072587601899745479425339734921654065357471753481768278965335553535948424504844178252699681270526161925070526242439218738552581162426694644088097201287106870344975361697382190574782979842079440532) else
    if u=3 then (63, 16122272418183617311417859535322214254782778024928163538342387897299466251091633803872335885547909993906584686611988650899845600434314054410384017759982756598377119876868892553349820258249339444695330817250296105215512057722437333790988799634030897221784052407874976) else
    if u=4 then (57, 833504226543757117996374695666195781657048504975487997312887839112826932252663270396373546026115098202741467698295290290259901451813124059167726189723617927606725486858986863101817994950944407177217118341308923081798827357338873435468083288) else
    if u=5 then (53, 11567109493473839050426481403601301797212705668959766457342010955817118909156319854048831779289109365024618861463526888874568106377765569830973111571421495048665355008545601118657700408740205630548494508016946781667637704593) else
    if u=6 then (54, 189514711769685780153773769149668939028961164112742641079376838626740668930669455335355121269562583631218698241001219818163735100620489361916095597531193847341726664359448974381213876615709036238161924921771992622274959435124190) else
    if u=7 then (55, 3105030985126987489555430763989437280860255316760525551627209907009843648666835968796988389445256388101372547241084002699325681301317106074051614987361206227190817003622292537024744678039172316252555084190791731097754302238052103671) else
    if u=8 then (57, 833501453169457381472489271693311194705754783723532598410362345679949506313923171720388659899729475430318087084146602172659712644397933473138116912686870988192023293265932938401047232202381445911611438478887334335077275942204070469410732688) else
    (0,0)

  let p20 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (68, 64487428252243107310567388849094799284577329852135988501997038917744212548533457207319305693323259137947900663487195300623734845178287881239621199284173229893614338563693083835064920509753303082523277530209096689418439045037080697511857490423461626010058682548039584) else
    if u=1 then (68, 64488891646928729839422129489968040703660610981281532929892265725040204672327934458865388652395978151285387340943742148292049862260872211480420391781866551600580875367646268007841462913346597879871164912749468000297568384293634090890463013934262448658416982307973009) else
    if u=2 then (64, 14319995379549775520828912544351977982065545492062810691728919819895330007853193654478142766222214031497764090642784220617050416577965400019550465704457512857958846836841109537163904512002169230548368069012234796523436942802676589995825821989713461614) else
    if u=3 then (57, 5780859542103742381325509090989115060091169521154722374305086502716730074194494344672657341113365079003583258105817827869433757278803746732115123837478386704665017482349787462254770372440285359666150186846563517180997713601) else
    if u=4 then (59, 388126619584780057133688906361611256704424041856711890688881674410988042788632324141861466989892673036593140564053831998537905243947681363136005040936850478146386320097183842668348085953672645946025973046577414610991189303680837624) else
    if u=5 then (57, 5783580733939463955947097312841946544372744691876535320867022539491274881979833317449336640240633065566308519664229896385103249272803326650454847564028798935865673275075677136642189323369702610577083676732808210293780294266) else
    if u=6 then (55, 86182905427734000403904399174651683661972979153628737767696293808013720125730390303829984145239279915351173297993007076392099494905780678090068175673614573090901924160731299079842887058437921444389518964853918961134) else
    if u=7 then (57, 5783578805895644778532298393485089211742592433676134296067518964094162928393494786340776309178510791536987898003911508001264248620315165914254364019095333087238308818297524041270215554088424271093254271267385670801807903416) else
    if u=8 then (58, 47379405307017993684492719779890997961386881391439451454765709482970333937904268039523729322350535464138386190024374585214539579485245138405474059318853621836707168973014579389523401010197937724613858759437564893565779423743256) else
    (0,0)

  let p21 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (69, 895090102359535092043227949627911578101318142989054243075823406740700016345920333889033115249413740108121141250279820547437447932089000581224202997206228439603939796230800148085811024666012447789443779911877669049344170001676191469956002393261254880) else
    if u=1 then (68, 218492585329584249556022615276011687908153853328971598115340392728620102229454973214103248841387288580419420886653206365651436839064048868474857016626297671589087560739722596972064163693543253399569295769697479259864714819325910748540519165414376) else
    if u=2 then (60, 2755702384585396718532228208579083877297736547446640801297925603547056974028938329269208760301897820404440274526939239469158571197531358091304049180912043084588861674923936318825834633094880313193210965642646722742706) else
    if u=3 then (64, 776258883913076495223486407659217590353547395639706806770541079380245845785198114991303947875467826975499137164077671490933199035691355904602846961309279006466621059194364387347063496161107896885083394463407617573047863443466678726) else
    if u=4 then (57, 40131136402290614409368338581467814129616470095042939593777683764739824371547484025906308756682999275741200617586010942072645440674297368444867519059225566023445890257824920943108401829224546536755490801520) else
    if u=5 then (56, 9797871262601351415294685854888214592971660053804199442720040325189325746175148522936581672463560348386600344690764246757952669384819897266919523676822792520330886515338483256820604785081409898132340121) else
    if u=6 then (58, 164378296463780517842080611526385422299426736520904343501100043058995284180958322241071001711959261096955245973945574497229819312245736823555228220320202828507064045337560806035906900048334059404641660251720040) else
    if u=7 then (59, 673297271284704733734583700715977179450523496617238889541943116516428068908995279378225635914138835967166018995326985891013347715847552091954139074253902870436714727249595764883146078348256639751383364396255280435) else
    if u=8 then (60, 2757820537774112694841284346646838652698848968929576384834234104929656063016140822392262253564243656697614764732671014102516288304632047962245405477883689888474579449334192675113211304448816198930111255585336592014104) else
    (0,0)

  let p22 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (69, 1516477023414198611861751981958047386788768440353044527901164135865819999941694194645012745639842609403243609747530245152300737292630048915283366526843325797421609859034291302806025485821039399408594933084579282474304782013761952) else
    if u=1 then (65, 86198726372058701861401428060199014380657002352957920279746941044976641759614786834006270784290966694849449583220804455554623913498011631611730285180665157618145825103805906404156923147330276203934340932392809718637) else
    if u=2 then (67, 361471713563494948404385160861104895399095378531369404736361163229176511349071084827644642797706020723604469626661131739860494848426812901046284361520543500443651622462660850352971342683399246791593788110134571039134018422) else
    if u=3 then (60, 2391762118805073400048702338286963561162255956045432000109838361119442965081132820244834374972036415309452628337501775145808391900688853638323327840756783625110594807279282033089115443808325021747963) else
    if u=4 then (59, 1167989551175453634095074332866323793837800037510795214675275719841239858156289664900300825596124846633746698961267579778996518307803495410818954215762676227526342072385871009234499814748108730772) else
    if u=5 then (58, 570334442317671253537895469835766022982408276845446491252808594920629252959466113954110777601063181571364721817358002309484253542378250520142131118416493357001263931677568795430244445152502922) else
    if u=6 then (61, 4898819823224342180305907249493064100338139288033025236343028865673968750593120820729668245189068389559521937581976795209845775503443189999657656562232820578431761052675272062852499752413122616785504822) else
    if u=7 then (60, 2392091324756696496834361043222888244771518220143481597167194822628116407031198505534869030377930034462473354709027025232885626626031662473551725120071474248037113773919276820184700608188066271635343) else
    if u=8 then (61, 4899017134073518381676137605415305621053109633722484405317328444346972301804679629688100186212407356175507416252434090844102268332074002682452057600270503813741352691396023248237917080095557995806569648) else
    (0,0)

  let p23 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (70, 2625796593277751329541662422644606239900580557188423917916011857037881923942087573102115216064675864933578653741562687449705209964227903901110530312677956503270929401417045504373821556857539712362495938276776000) else
    if u=1 then (65, 2338891019778113100604652622707043570894844914369674542270538057363632974306670016219265486404861326733781639701760470527249751993612797721851733260943032819683452415445053707386434068214361050303) else
    if u=2 then (61, 2129182602385547056412762688377735204087711710548662418888881932049184359487783068690931732245744895935048890153861989598676897946812065591430646818178510006645236471776683427783486098) else
    if u=3 then (63, 2227780014959444043759694952123118323372743065887928316710088008975576454491617232798035867196675978909618410211202409612147458114075362878875128658185270736755739581938415851827046305554576) else
    if u=4 then (61, 2124506793535842656786118026994207554715808433425353292476371140218430843396470867713571358663101945093230378282703579863536959531200849863188804272366240591034093711055560794705355528) else
    if u=5 then (63, 2227751463979534952511142806016176671530916857494292183367791789996934270669866994854913751612940738351098219451335521888569424554152703557555773992834321600463071227018734303868645261934206) else
    if u=6 then (62, 2175558713711345866002798237431820297800592446803860397740073491586028185489007067243183121637430326401615925565562936197829643868451422123660125415781502631858236494485624282518759813750) else
    if u=7 then (63, 2227757266537437061450523511177282072604663239417712155007993119926109565982690330759145425734295057159030320500079618146748366892678965531865054901488579904274653123097661127479163248970706) else
    if u=8 then (62, 2175536365577094621999647452879060973135842761353686001001952120270696433765579121711078027477435354747901615875840468583298510714113914378169791281149504449757018371106574967281250648520) else
    (0,0)

  let p24 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (77, 20548014227097736987704479639161721466865553135396040373661998257461256826727846762329403267410591566909206413306927405521017566129422810147500892359175384081191368837758061374070983621244943021773081156538656) else
    if u=1 then (73, 299057602964232412932562764746345576729972313990222054057300313248566871136613592219420060400970624263537670800860492602824086107398871312177004543999487283262001897723529133633260908370366030134651) else
    if u=2 then (71, 1140460675416016624068966973614195226322537152364780157284273488325545319555299011596667850426837745341165351379193326326570356243158356613308521790221487668031400354958390830324397550435381654) else
    if u=3 then (68, 8503471263507984817968266619236074495236662314735757206107865542626472981361438940875355072178462369117784873090387641125157360065404913269573833188416122954507702268273483279797712977) else
    if u=4 then (65, 63273866631159097283234681018986426869503609177887035423256267432452148056392451609480979761116576245834585472422044184416493015632634170516899789173795439214248614872921954856) else
    if u=5 then (65, 63368014681254959631349377691842180951659205341196020888236368698619290463394819167922055552428992478898201415648259794596595502756921195780087717837314775931252675089742409541) else
    if u=6 then (65, 63272648769529385604153002088797137514830178981180945884446731093679725637296061929783707568312234958334514955149565878854227222842591727120815069935764083296476556194528631516) else
    if u=7 then (64, 123896581618923325271604348167137502653220806053611976041516894734940581663348113928068610962039046562541147649030779544441953320901181371108896802753621733238110466105609042) else
    if u=8 then (66, 32409740469812465358210942774167427186171796526094692818432180772656354601366623354269911438790577155422334588398289641336445754001712204973319752115647580892778583014170878950840) else
    (0,0)

  let p25 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (76, 531007121075506501084769189405670380420417477625273273212957932051025165876712926865356741950650529487471173937236778208227793128584557916682524290332747977185340666235990798294298784) else
    if u=1 then (70, 1885919494088866099392622778865699962583136951389227885744870344715231226643869187079905094806028171535775296329973599823705852137680365243618536026325648569749694047625) else
    if u=2 then (66, 438927077064090147017125789312671458660311495491953601747962236997139516321908286474103380236022050074801279527304133463299084627601311082156662701675275342070) else
    if u=3 then (65, 1719166408687278315508613768555984285015374417404191972605786381670283828284103436330883718301117437906958813217956350644184376109686728083107592274251808855) else
    if u=4 then (64, 6698265162827117798569345161394740053395414256279563023787371579739724742918329475505422743575360483842561019244300270938305763650660703114707125385480304) else
    if u=5 then (66, 439532259912112059132768420681239316214986116959181616890352584168910721060869714001378460836058109336986047013749609711334450517067451789592356322413612697445) else
    if u=6 then (67, 112408571398043579295761473280189281421997860356363297862266047227264091472153306469308051659772189229396320660676279961253789756515620862451889664759548529624870) else
    if u=7 then (66, 439586269117817592098320406423005871875588950120707670672241448319700446829969086983131894218018556291124886047156482105450306571919440839211632567997816924020) else
    (0,0)

  let p26 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (80, 1886744471274868789354103038238837216913241942322078552554208477241134813816998362297857207813929159810720076726886545393445653309060943458492694080516357951228009510816) else
    if u=1 then (77, 900594104948983652333244649959203601136035340088560108580215982467518922575064974396690544948597120680524897441638336713821168240573563724600676494540344622309317) else
    if u=2 then (75, 54905613753277028622480568388636406435512446464692744784340401652530530903307690870267541283905086107218056086140218118046205355431985255424786864193340002562) else
    if u=3 then (72, 26280567322975322638296621188117004125230098483723546239156816673982267526283099875023091929279413095140091085045404798081040631288396766152871150146166) else
    if u=4 then (72, 26154460042808945091266379087625727407733138353674955400754404151053328707356895470051297031164802370485338730778793150029308679793219924167453583708016) else
    if u=5 then (69, 12579039983096709777570423946259499987642059530309065931466777402456603452815347461746808259368003622775962727062178323291254218358095166552672672) else
    if u=6 then (70, 1591861293282988993889145142490954215790214395043421961005459771893112440361181043540363670431939837076903717307316603821961372574682725447051059612) else
    (0,0)

  let p27 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (79, 23773478833734566110863057602508770605181683204377839953717959291720325858096466059721435025816959422927454764064673057122841962205826628263296) else
    if u=1 then (73, 359108024292845171132337874013153624692086715554626208175512905476293673292951763368375012229893746196696057864531378855344242028683) else
    if u=2 then (72, 5519849126766253325984160988958324209897649570961704828854035994063728722962319031944409154218469801136565231844774524272221337838) else
    if u=3 then (75, 1453818353658629200269527877373513325889757583446388657115590658473575942024258884039448733600941440002741774050096252884664233309842046) else
    if u=4 then (74, 22689433365893479413435136168623251480413966583439540000603538449459106749106800170149305315217094190397487436632421419997794108995620) else
    if u=5 then (75, 1453857844737069943868861578558048702840749695914756658366036552174968829669637117751403094426019435175324376277997649273656356528294896) else
    (0,0)

  let p28 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (78, 1206092081460639208505835821820750124451173900611141667585554254986472880601784684218205843245492213976864381888204992) else
    if u=1 then (80, 1359999277594975274352119237223087973832077031274864950030843648834684348451523732978290044262345667989470599346620454215) else
    if u=2 then (79, 40036385364841167623364363975939083562992461526831061518002202373506332068892002679178698377102914590066647420730277404) else
    if u=3 then (76, 1355687438811620310445552500665817370437666954453544607033989869256283332007761434884525337180273879520841150795650) else
    if u=4 then (79, 40120014697216572242131841455278225251798259802072786608615803877453664249839459517970749457156846099517797150454469924) else
    (0,0)

  let p29 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (83, 4347790860533772188562030365504511109261117373265882720436058151049074672814925254282984354384167840) else
    if u=1 then (82, 271195962736918532420342309343203500167243566083437767160984868978440966258770921651245946811218795) else
    if u=2 then (76, 15996636874705681930396899063002003323629908602408055313185225820534003920431894694584215452) else
    if u=3 then (80, 1070049275855953833550990787798863016725033502521929908981692684655404427752114439738198932454222) else
    (0,0)

  let p30 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (87, 1788499913163034754966225802701595832672246144675326237805470644564743508494432) else
    if u=1 then (87, 3175913288606340551238800240215175278135015304606065976993480172726849671171782) else
    if u=2 then (88, 14266379172116031420679681009993126057171488133131307657276128151227619291340154) else
    (0,0)

  let p31 (u : ℕ) : ℕ × ℕ :=
    if u=0 then (87, 5707419158449084559372114181313503650797636296555456) else
    if u=1 then (87, 12099594099937589415676046600630742982834177680302631) else
    (0,0)

  let P (u : ℕ) : ℕ → ℕ × ℕ :=
    if u=0 then p0 else
    if u=1 then p1 else
    if u=2 then p2 else
    if u=3 then p3 else
    if u=4 then p4 else
    if u=5 then p5 else
    if u=6 then p6 else
    if u=7 then p7 else
    if u=8 then p8 else
    if u=9 then p9 else
    if u=10 then p10 else
    if u=11 then p11 else
    if u=12 then p12 else
    if u=13 then p13 else
    if u=14 then p14 else
    if u=15 then p15 else
    if u=16 then p16 else
    if u=17 then p17 else
    if u=18 then p18 else
    if u=19 then p19 else
    if u=20 then p20 else
    if u=21 then p21 else
    if u=22 then p22 else
    if u=23 then p23 else
    if u=24 then p24 else
    if u=25 then p25 else
    if u=26 then p26 else
    if u=27 then p27 else
    if u=28 then p28 else
    if u=29 then p29 else
    if u=30 then p30 else
    if u=31 then p31 else
    fun _ => (0,0)
  refine ⟨S,T,P,by decide +kernel,?_⟩
  intro y
  fin_cases y <;> decide +kernel

end FermionJoint

section
open OMA.S_fermionic_k_body_purity_slater_maximal
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
namespace FermionJoint

lemma physical {d k : ℕ} (Ψ : (Fin (k+k) → Fin d) → ℂ)
    (hC : ((k+k).choose k:ℝ)^2 * purity Ψ ≤ ((k+k).choose k:ℝ)) :
    purity Ψ ≤ 1 / ((k+k).choose k:ℝ) := by
  have hc : 0 < ((k+k).choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
  apply (le_div_iff₀ hc).mpr
  apply le_of_mul_le_mul_left _ hc
  nlinarith only [hC]

/-- The balanced cut at k=16 in the range of #373864. Here we use
joint symmetry at multiple anchors. -/
theorem exceptional : ∀ d k : ℕ, k=16 → k+k ≤ d →
    ∀ Ψ : (Fin (k+k) → Fin d) → ℂ, Antisymmetric Ψ →
      ∑ f, ‖Ψ f‖^2=1 → purity Ψ ≤ 1 / ((k+k).choose k:ℝ) := by
  intro d k hk _ Ψ ha hn
  obtain ⟨F,h0,hf,h12,h23,hrows⟩ := parameters Ψ ha hn
  apply physical
  rw [← hf]
  apply dual (by omega : k ≤ k+k) F h0 h12 h23 hrows
  subst k
  exact case32

lemma single {d k : ℕ}
    (h : ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →
      (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (AquilaGeneral.V k k x i b : ℝ)) ∧
        (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧
        (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →
      W 0 0 ≤ ((k+k).choose k:ℝ))
    (Ψ : (Fin (k+k) → Fin d) → ℂ) (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) :
    purity Ψ ≤ 1 / ((k+k).choose k:ℝ) := by
  obtain ⟨F,_,hf,_,h23,hrows⟩ := parameters Ψ ha hn
  apply physical
  rw [← hf]
  exact h (F k) (h23 k) (fun x=>hrows k k rfl x (Nat.le_of_lt_succ x.isLt))

end FermionJoint

end

/-! A finite fourth-moment proof passing a middle-cut bound at 2k
particles to the smaller middle cut at 2k+1 particles.

@bigdog69-lab with OpenAI Codex (GPT-6), December 2026.
Uses the one-particle theorem and rectangular Gram identity of the
merged parent by @mrjohnson27. Licensed under Apache 2.0. -/

open OMA.S_fermionic_k_body_purity_slater_maximal
open BigOperators
noncomputable section
namespace MiddleTransfer

set_option maxRecDepth 8000 in
set_option maxHeartbeats 10000000 in
theorem to_odd {k d : ℕ} (bal : ∀ A : (Fin (k+k) → Fin d) → ℂ, Antisymmetric A →
        ∑ x, ‖A x‖^2=1 → purity A ≤ 1/((k+k).choose k:ℝ))
    (ψ : (Fin (k+(k+1)) → Fin d) → ℂ) (ha : Antisymmetric ψ) (hn : ∑ f, ‖ψ f‖^2=1) :
    purity ψ ≤ 1/((k+(k+1)).choose k:ℝ) := by
 let Word (m l : ℕ) := Fin m → Fin l
 let D := Word 1 d
 /- The phase of a coordinate and a cyclic permutation of its four values. -/
 let Seed := Bool × Bool
 let phase : Seed → ℂ := fun
  | (false,false) => 1
  | (true,false) => Complex.I
  | (true,true) => -1
  | (false,true) => -Complex.I

 let turn : Seed ≃ Seed := {
  toFun z := (!z.2,z.1)
  invFun z := (z.2,!z.1)
  left_inv z := by rcases z with ⟨a,b⟩; cases a <;> cases b <;> rfl
  right_inv z := by rcases z with ⟨a,b⟩; cases a <;> cases b <;> rfl

 }
 have phase_turn (z : Seed) : phase (turn z)=Complex.I*phase z := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> simp [turn,phase,Complex.I_mul_I]

 have phase_unit (z : Seed) : phase z * star (phase z)=1 := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> simp [phase,Complex.I_mul_I]

 let Roll (D : Type) := D → Seed

 let twist (a : D) : Roll D ≃ Roll D :=
  Equiv.piCongrRight (fun i : D => if i=a then turn else Equiv.refl Seed)

 have at_twist (a : D) (z : Roll D) :
  phase (twist a z a) = Complex.I*phase (z a) := by
  change phase ((if a=a then turn else Equiv.refl Seed) (z a)) = _
  rw [if_pos rfl]
  exact phase_turn _

 have away_twist (a b : D) (z : Roll D) (h : b ≠ a) :
  phase (twist a z b)=phase (z b) := by
  change phase ((if b=a then turn else Equiv.refl Seed) (z b)) = _
  rw [if_neg h]
  rfl

 have sum_vanish (a : D) (f : Roll D → ℂ) (s : ℂ) (hs : s ≠ 1)
     (hf : ∀ z, f (twist a z)=s*f z) : ∑ z, f z=0 := by
  have hh := Equiv.sum_comp (twist a) f
  simp_rw [hf] at hh
  rw [← Finset.mul_sum] at hh
  exact (mul_eq_zero.mp (show (s-1)*(∑ z,f z)=0 by rw [sub_mul,one_mul,hh,sub_self])).resolve_left (sub_ne_zero.mpr hs)

 let weight (z : Roll D) (a b : D) := phase (z a)*star (phase (z b))

 have diagonal (z : Roll D) (a : D) : weight z a a=1 := phase_unit _

 have vanish₂ {a b : D} (h : a ≠ b) : ∑ z : Roll D, weight z a b=0 := by
  apply sum_vanish a _ Complex.I (by intro e; have t := congrArg Complex.re e; simp at t)
  intro z
  unfold weight
  rw [at_twist,away_twist a b z h.symm,mul_assoc]

 have vanish₄ {a b c d : D} (hb : a ≠ b) (hc : a ≠ c) :
     ∑ z : Roll D, weight z a b * weight z d c = 0 := by
  by_cases hd : d=a
  · subst d
    apply sum_vanish a _ (-1) (by norm_num)
    intro z
    unfold weight
    rw [at_twist,away_twist a b z hb.symm,away_twist a c z hc.symm]
    calc
      _ = (Complex.I*Complex.I)*(phase (z a)*star (phase (z b))*(phase (z a)*star (phase (z c)))) := by ring
      _ = _ := by rw [Complex.I_mul_I]
  · apply sum_vanish a _ Complex.I (by intro e; have t := congrArg Complex.re e; simp at t)
    intro z
    unfold weight
    rw [at_twist,away_twist a b z hb.symm,away_twist a c z hc.symm,away_twist a d z hd]
    ring

 let Space (D : Type) := Roll D ⊕ D

 let sample : Space D → D → ℂ := fun
  | .inl z, i => phase (z i)
  | .inr j, i => if i=j then 1 else 0

 let mass : Space D → ℝ := fun
  | .inl _ => (Fintype.card (Roll D) : ℝ)⁻¹
  | .inr _ => 1

 have mass_nonneg (w : Space D) : 0 ≤ mass w := by
  cases w <;> simp [mass]

 let factor (w : Space D) (i j : D) := sample w i * star (sample w j)

 /- Finite fourth moments. A basis term restores the second pairing on
 the full diagonal, missing from the fourth moment of a unit phase. -/
 have wick (a b c d : D) :
     ∑ w : Space D, (mass w:ℂ) * (factor w a b * star (factor w c d)) =
     (if a=b ∧ c=d then 1 else 0) + (if a=c ∧ b=d then 1 else 0) := by
  have main : ∑ z : Roll D, weight z a b * weight z d c =
      if (a=b ∧ c=d) ∨ (a=c ∧ b=d) then (Fintype.card (Roll D):ℂ) else 0 := by
    by_cases hab : a=b
    · subst b
      by_cases hcd : c=d
      · subst d; simp [diagonal]
      · simp only [diagonal,one_mul,vanish₂ (Ne.symm hcd)]
        rw [if_neg]; grind
    · by_cases hac : a=c
      · subst c
        have red (z : Roll D) : weight z a b * weight z d a = weight z d b := by
          unfold weight
          calc
           _ = phase (z a)*star (phase (z a))*(phase (z d)*star (phase (z b))) := by ring
           _ = _ := by rw [phase_unit,one_mul]
        simp_rw [red]
        by_cases hbd : b=d
        · subst d; simp [diagonal]
        · simp [vanish₂ (Ne.symm hbd),hbd,hab]
      · simp [vanish₄ hab hac,hab,hac]
  have basis : ∑ i : D, (mass (Sum.inr i):ℂ) *
      (factor (Sum.inr i) a b * star (factor (Sum.inr i) c d)) =
      if b=a ∧ c=a ∧ d=a then 1 else 0 := by
    rw [Fintype.sum_eq_single a]
    · by_cases hb : b=a <;> by_cases hc : c=a <;> by_cases hd : d=a <;>
        simp [mass,factor,sample,hb,hc,hd]
    · intro i hi; simp [factor,sample,Ne.symm hi]
  rw [Fintype.sum_sum_type,basis]
  have cut (z : Roll D) :
      (mass (Sum.inl z):ℂ) * (factor (Sum.inl z) a b * star (factor (Sum.inl z) c d)) =
      (Fintype.card (Roll D):ℂ)⁻¹*(weight z a b * weight z d c) := by
    simp [factor,mass,sample,weight,star_mul]
  simp_rw [cut]
  rw [← Finset.mul_sum, main]
  by_cases p : a=b ∧ c=d
  · by_cases q : a=c ∧ b=d
    · obtain ⟨rfl,rfl⟩ := p
      obtain ⟨rfl,_⟩ := q
      simp
    · rw [if_pos (Or.inl p),if_pos p,if_neg q,if_neg (show ¬ (b=a ∧ c=a ∧ d=a) by grind)]
      simp
  · by_cases q : a=c ∧ b=d
    · rw [if_pos (Or.inr q),if_neg p,if_pos q,if_neg (show ¬ (b=a ∧ c=a ∧ d=a) by grind)]
      simp
    · rw [if_neg (not_or.mpr ⟨p,q⟩),if_neg p,if_neg q,if_neg (show ¬ (b=a ∧ c=a ∧ d=a) by grind)]
      simp

 let evalForm (T : D → D → ℂ) (w : Space D) : ℂ :=
  ∑ i, ∑ j, factor w i j * T i j

 /- A quadratic form in the phases. Its second moment has exactly two terms. -/
 have bilinear (T : D → D → ℂ) :
     ∑ w : Space D, mass w * ‖evalForm T w‖^2 =
       ‖∑ i,T i i‖^2 + ∑ i,∑ j, ‖T i j‖^2 := by
  have norm (z : ℂ) : ((‖z‖^2 : ℝ):ℂ)=z*star z := FermionComplement.normSq_complex z
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add,norm]
  let F := fun (w : Space D) (i j k l : D) =>
     ((mass w:ℂ)*(factor w i j * star (factor w k l))) * (T i j * star (T k l))
  have h (w : Space D) : (mass w:ℂ) * (evalForm T w * star (evalForm T w)) =
      ∑ i,∑ j,∑ k,∑ l, F w i j k l := by
    unfold evalForm
    simp only [star_sum,star_mul,Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    unfold F; ring
  have inner (i j k l : D) : ∑ w, F w i j k l =
       ((if i=j ∧ k=l then 1 else 0:ℂ)+(if i=k ∧ j=l then 1 else 0:ℂ))*
         (T i j*star (T k l)) := by
    unfold F
    rw [← Finset.sum_mul,wick]
  simp_rw [h]
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, ∑ w, F w i j k l := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.sum_comm]
    _ = _ := by
        simp_rw [inner,add_mul,Finset.sum_add_distrib]
        simp [ite_and,ite_mul,star_sum,Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]

 let mix {X : Type} (A : D → X → ℂ) (w : Space D) (x : X) := ∑ i, sample w i * A i x

 have mix_prod {X : Type} [Fintype X] (A B : D → X → ℂ) (w : Space D) :
     ∑ x, mix A w x * star (mix B w x) =
      evalForm (fun i j => ∑ x, A i x*star (B j x)) w := by
  unfold mix evalForm factor
  simp only [star_sum,star_mul,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  apply Finset.sum_congr rfl;intro x _
  ring

 /- Sum of squared masses of the contracted states, including all off-diagonal pairings. -/
 have mix_norm {X : Type} [Fintype X] (A : D → X → ℂ) :
    ∑ w, mass w * (∑ x, ‖mix A w x‖^2)^2 =
      (∑ i,∑ x, ‖A i x‖^2)^2 + ∑ i,∑ j,‖∑ x, A i x * star (A j x)‖^2 := by
  have h (f : X → ℂ) : ∑ x, f x * star (f x) = ((∑ x, ‖f x‖^2 : ℝ):ℂ) := by
    simp only [Complex.ofReal_sum,FermionComplement.normSq_complex]
  have b := bilinear (fun i j => ∑ x, A i x * star (A j x))
  have hs (w : Space D) : evalForm (fun i j => ∑ x, A i x * star (A j x)) w =
         ((∑ x, ‖mix A w x‖^2:ℝ):ℂ) := by rw [← mix_prod A A w,h]
  have hd : ∑ i,∑ x, A i x * star (A i x) = ((∑ i,∑ x, ‖A i x‖^2:ℝ):ℂ) := by
    simp only [Complex.ofReal_sum,FermionComplement.normSq_complex]
  simp only [hs,hd,Complex.norm_real,Real.norm_eq_abs,sq_abs] at b
  exact b

 have mix_gram {X Y : Type} [Fintype X] [Fintype Y] (A : D → X → Y → ℂ) :
    ∑ w : Space D, mass w *
      (∑ x,∑ u, ‖∑ y, mix (fun i => A i x) w y * star (mix (fun i => A i u) w y)‖^2) =
    (∑ x,∑ u, ‖∑ i,∑ y, A i x y * star (A i u y)‖^2) +
    (∑ y,∑ v, ‖∑ i,∑ x, A i x y * star (A i x v)‖^2) := by
  let M := fun (ix : D × X) (y : Y) => A ix.1 ix.2 y
  have flip : (∑ x,∑ u,∑ i,∑ j, ‖∑ y, A i x y * star (A j u y)‖^2)
           = (∑ y,∑ v, ‖∑ i,∑ x, A i x y * star (A i x v)‖^2) := by
    have h : (∑ p,∑ q, ‖∑ y, M p y * star (M q y)‖^2) =
            (∑ y,∑ v, ‖∑ p, M p y * star (M p v)‖^2) :=
       FermionComplement.gram_purity_symm M
    simp only [Fintype.sum_prod_type,M] at h
    rw [← h]
    calc
     _ = ∑ x,∑ i,∑ u,∑ j, ‖∑ y, A i x y*star (A j u y)‖^2 := by
       apply Finset.sum_congr rfl;intro x _;rw [Finset.sum_comm]
     _ = ∑ i,∑ x,∑ u,∑ j, ‖∑ y, A i x y*star (A j u y)‖^2 := by rw [Finset.sum_comm]
     _ = _ := by
       apply Finset.sum_congr rfl;intro i _
       apply Finset.sum_congr rfl;intro x _
       rw [Finset.sum_comm]
  rw [← flip]
  simp_rw [Finset.mul_sum,mix_prod]
  rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro x _
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro u _
  exact bilinear (fun i j => ∑ y, A i x y * star (A j u y))

 /- Exchange whole blocks by relabelling the slots. -/
 let exchange (s t : ℕ) : Fin (s+t) ≃ Fin (t+s) :=
   (finSumFinEquiv (m:=s) (n:=t)).symm.trans
     ((Equiv.sumComm (Fin s) (Fin t)).trans (finSumFinEquiv (m:=t) (n:=s)))

 have exchange_apply {s t : ℕ} (i : Word s d) (x : Word t d) :
     (Fin.append x i) ∘ exchange s t = Fin.append i x := by
   funext j
   refine Fin.addCases (fun n => ?_) (fun n => ?_) j <;>
    simp [exchange,Function.comp_apply,Fin.append_left,Fin.append_right]

 let contract {N : ℕ} (ψ : Word (N+1) d → ℂ) (i : Word 1 d) (a : Word N d) : ℂ :=
   ψ (Fin.append a i)

 have contract_mass {N : ℕ} (ψ : Word (N+1) d → ℂ) :
     (∑ i,∑ a, ‖contract ψ i a‖^2)=(∑ f, ‖ψ f‖^2) := by
   rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) N 1) (fun f => ‖ψ f‖^2)]
   rw [Fintype.sum_prod_type,Finset.sum_comm]
   rfl

 have contract_alt {N : ℕ} (ψ : Word (N+1) d → ℂ) (ha : Antisymmetric ψ) (i : Word 1 d) :
     Antisymmetric (contract ψ i) := by
   intro σ f
   let τ : Equiv.Perm (Fin (N+1)) := finSumFinEquiv.permCongr (Equiv.sumCongr σ (Equiv.refl (Fin 1)))
   have sign : Equiv.Perm.sign τ=Equiv.Perm.sign σ := by
     simp [τ,Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr]
   have eq : Fin.append (f ∘ σ) i = Fin.append f i ∘ τ := by
     funext x
     refine Fin.addCases (fun n => ?_) (fun n => ?_) x <;>
      simp [τ, Equiv.permCongr_apply, Equiv.sumCongr_apply,Function.comp_apply,Fin.append_left,Fin.append_right]
   unfold contract
   rw [eq,ha,sign]

 have pauli {N : ℕ} (ψ : Word (N+1) d → ℂ) (ha : Antisymmetric ψ) (hn : ∑ f, ‖ψ f‖^2=1) :
    (∑ i,∑ j,‖∑ b, contract ψ i b * star (contract ψ j b)‖^2) ≤
       1/((N+1:ℕ):ℝ) := by
   let e := exchange N 1
   let φ : Word (1+N) d → ℂ := fun f => ψ (f ∘ e)
   have al : Antisymmetric φ := by
     intro σ f
     let τ := (e.trans σ).trans e.symm
     have he : (f ∘ σ) ∘ e=(f ∘ e) ∘ τ := by
       funext x; simp [τ,Function.comp_apply]
     have s : Equiv.Perm.sign τ=Equiv.Perm.sign σ :=
       Equiv.Perm.sign_trans_trans_symm σ e
     unfold φ
     rw [he,ha,s]
   have reduce (i : Word 1 d) (x : Word N d) :
       φ (Fin.append i x)=contract ψ i x := by
     unfold φ e contract
     rw [exchange_apply]
   have no : ∑ f, ‖φ f‖^2=1 := by
     rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) 1 N) (fun f => ‖φ f‖^2),Fintype.sum_prod_type]
     change ∑ i,∑ x, ‖φ (Fin.append i x)‖^2=1
     simp_rw [reduce]
     exact (contract_mass ψ).trans hn
   have h := FermionPauli.purity_one φ al no
   unfold purity rdm at h
   simp only [reduce,Nat.choose_one_right,show 1+N=N+1 by omega] at h
   exact h

 have homogeneous (C : ℝ) (hC : 0<C)
     (bal : ∀ A : Word (k+k) d → ℂ, Antisymmetric A →
       ∑ x, ‖A x‖^2=1 → purity A ≤ 1/C)
     (v : Word (k+k) d → ℂ) (ha : Antisymmetric v) :
     C * purity v ≤ (∑ x, ‖v x‖^2)^2 := by
   let t := ∑ x, ‖v x‖^2
   have ht : 0 ≤ t := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
   rcases ht.eq_or_lt with hz|hp
   · have h0 (x : Word (k+k) d) : v x=0 := by
       have hh : ‖v x‖^2 ≤ t := Finset.single_le_sum (f:=fun y => ‖v y‖^2)
         (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
       exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v x‖])
     simp [purity,rdm,h0]
   let s := (Real.sqrt t)⁻¹
   let A := fun x => (s:ℂ) * v x
   have alt : Antisymmetric A := by
     intro σ x
     unfold A
     rw [ha];ring
   have sq : s^2=t⁻¹ := by simp [s,inv_pow,Real.sq_sqrt ht]
   have hnorm : ∑ x, ‖A x‖^2=1 := by
     simp only [A,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,← Finset.mul_sum]
     exact inv_mul_cancel₀ hp.ne'
   have G (x y : Word k d) : rdm A x y=(s:ℂ)^2 * rdm v x y := by
     unfold rdm A
     rw [Finset.mul_sum]
     apply Finset.sum_congr rfl; intro i _
     simp [star_mul]
     ring
   have eq : purity A = (t^2)⁻¹ * purity v := by
     unfold purity
     simp only [G,norm_mul,mul_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq,
       inv_pow,Finset.mul_sum]
   have h := (le_div_iff₀ hC).mp (bal A alt hnorm)
   rw [eq,mul_assoc,inv_mul_le_iff₀ (sq_pos_of_pos hp),mul_one,mul_comm] at h
   simpa only [mul_comm] using h

 let branch (ψ : Word (k+(k+1)) d → ℂ) (i : Word 1 d) (x y : Word k d) : ℂ :=
   contract (N:=k+k) ψ i (Fin.append x y)

 have reassoc (ψ : Word (k+(k+1)) d → ℂ) (i : Word 1 d) (x y : Word k d) :
     branch ψ i x y = ψ (Fin.append x (Fin.append y i)) := by
  unfold branch contract
  rw [Fin.append_assoc]
  rfl

 have row_part (ψ : Word (k+(k+1)) d → ℂ) (x u : Word k d) :
     ∑ i,∑ y, branch ψ i x y * star (branch ψ i u y) = rdm ψ x u := by
  unfold rdm
  rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Fin d) k 1) (fun f =>
         ψ (Fin.append x f) * star (ψ (Fin.append u f))), Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [reassoc]
  rfl

 have col_part (ψ : Word (k+(k+1)) d → ℂ) (ha : Antisymmetric ψ) (y v : Word k d) :
     ∑ i,∑ x, branch ψ i x y * star (branch ψ i x v) = rdm ψ y v := by
  rw [← row_part]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro x _
  have flip (u z : Word k d) :
     branch ψ i z u = ((Equiv.Perm.sign (exchange k k):ℤ):ℂ) * branch ψ i u z := by
    have t := contract_alt (N:=k+k) ψ ha i (exchange k k) (Fin.append u z)
    rw [exchange_apply] at t
    exact t
  rw [flip y x,flip v x]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (exchange k k)) with e | e <;> simp [e]

 let outcome (ψ : Word (k+(k+1)) d → ℂ) (w : Space (Word 1 d)) : Word (k+k) d → ℂ :=
   mix (contract (N:=k+k) ψ) w

 have outcome_alt (ψ : Word (k+(k+1)) d → ℂ) (ha : Antisymmetric ψ) (w : Space (Word 1 d)) :
     Antisymmetric (outcome ψ w) := by
  intro σ f
  unfold outcome mix
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [contract_alt (N:=k+k) ψ ha i σ f]
  ring

 have outcome_purity (ψ : Word (k+(k+1)) d → ℂ) (ha : Antisymmetric ψ) :
     ∑ w, mass w * purity (outcome ψ w) = 2*purity ψ := by
  have h := mix_gram (branch ψ)
  rw [two_mul]
  refine h.trans (congrArg₂ (· + ·) ?_ ?_)
  · unfold purity
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro u _
    exact congrArg (fun z : ℂ => ‖z‖^2) (row_part ψ x u)
  · unfold purity
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro u _
    exact congrArg (fun z : ℂ => ‖z‖^2) (col_part ψ ha x u)

 have outcome_mass (ψ : Word (k+(k+1)) d → ℂ) (ha : Antisymmetric ψ) (hn : ∑ f, ‖ψ f‖^2=1) :
    ∑ w,mass w * (∑ x, ‖outcome ψ w x‖^2)^2 ≤ 1+1/((k+k+1:ℕ):ℝ) := by
  unfold outcome
  have s := (contract_mass (N:=k+k) ψ).trans hn
  rw [mix_norm,s,one_pow]
  exact add_le_add_right (pauli (N:=k+k) ψ ha hn) 1
 let C := ((k+k).choose k:ℝ)
 let D := ((k+(k+1)).choose k:ℝ)
 have cpos : 0<C := by unfold C; exact_mod_cast Nat.choose_pos (by omega : k≤k+k)
 have dpos : 0<D := by unfold D; exact_mod_cast Nat.choose_pos (by omega : k≤k+(k+1))
 have h : C * (2*purity ψ) ≤ 1+1/((k+k+1:ℕ):ℝ) := by
   rw [← outcome_purity ψ ha,Finset.mul_sum]
   refine le_trans ?_ (outcome_mass ψ ha hn)
   apply Finset.sum_le_sum;intro w _
   rw [mul_left_comm]
   exact mul_le_mul_of_nonneg_left
     (homogeneous C cpos bal (outcome ψ w) (outcome_alt ψ ha w)) (mass_nonneg w)
 have hc : C*((k+k+1:ℕ):ℝ) = D*((k+1:ℕ):ℝ) := by
   have e := Nat.choose_mul_succ_eq (k+k) k
   rw [show k+k+1-k=k+1 by omega] at e
   unfold C D; exact_mod_cast e
 have hnpos : 0 < ((k+k+1:ℕ):ℝ) := by positivity
 have hm := (mul_le_mul_of_nonneg_right h hnpos.le)
 rw [add_mul,one_mul,div_mul_cancel₀ _ hnpos.ne'] at hm
 rw [mul_assoc, mul_comm (2*purity ψ), ← mul_assoc, hc] at hm
 apply (le_div_iff₀ dpos).mpr
 apply le_of_mul_le_mul_right _ (by positivity : 0<2*((k+1:ℕ):ℝ))
 push_cast at hm ⊢
 linarith only [hm]

end MiddleTransfer
end


section
open BigOperators Finset
open OMA.S_fermionic_k_body_purity_slater_maximal
open private AquilaGeneral.V from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
namespace OffsetCheck

lemma sign_sound {t L y : ℤ} (_hL : 0 < L) (ht : -L ≤ t) (hn : t < 0)
    (he : y % (2*L) < L) (h : ∃ q, y = t+2*L*q) : False := by
  obtain ⟨q,rfl⟩ := h
  have hq : (t+2*L*q) % (2*L) = (t+2*L) % (2*L) := by
    rw [Int.add_mul_emod_self_left]
    simpa only [mul_one] using (Int.add_mul_emod_self_left t (2*L) 1).symm
  rw [hq,Int.emod_eq_of_lt (by omega) (by omega)] at he
  omega

lemma radix_sound {α : Type*} (s : Finset α) (c : α → ℤ) (e : α → ℕ)
    {B : ℤ} (hB : 1 ≤ B) (m : ℕ) (T : ℤ) (hT : 0 ≤ T)
    (h0 : 2*((∑ i ∈ s, |c i|)+T)+1 ≤ B)
    (ht : (2*((∑ i ∈ s, c i * B^(e i)) - T*B^m)+B^m) % (2*B^(m+1)) < B^(m+1)) :
    T ≤ ∑ i ∈ s, if e i=m then c i else 0 := by
  let low (i : α) := if e i < m then c i * B^(e i) else 0
  let mid (i : α) := if e i=m then c i else 0
  let top (i : α) := if m < e i then c i * B^(e i-(m+1)) else 0
  let w (i : α) := if e i ≤ m then c i * B^(e i) else 0
  have hpos : 0 < B := by omega
  have hp : 0 < B^m := pow_pos hpos _
  have ha (i : α) : |w i| ≤ |c i| * B^m := by
    unfold w
    split
    · rename_i hi
      rw [abs_mul,abs_of_pos (pow_pos hpos _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hi) (abs_nonneg _)
    · rw [abs_zero]; positivity
  have hb : 2*(∑ i ∈ s, low i) < B^m := by
    have h1 (i : α) : 2 * low i * B ≤ 2 * |c i| * B^m := by
      unfold low
      split
      · rename_i hi
        have he := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.succ_le_of_lt hi))
          (abs_nonneg (c i))
        have hc := mul_le_mul_of_nonneg_right (le_abs_self (c i)) (pow_pos hpos (e i+1)).le
        rw [pow_succ] at hc he
        linarith only [hc,he]
      · simp; positivity
    have h2 := Finset.sum_le_sum (s:=s) fun i _=> h1 i
    rw [←sum_mul,←mul_sum,←sum_mul,←mul_sum] at h2
    apply (mul_lt_mul_iff_left₀ hpos).mp
    linarith only [h2,mul_lt_mul_of_pos_right
      (show 2*(∑ i ∈ s, |c i|) < B by omega) hp]
  have hv : -(B^(m+1)) ≤ 2*((∑ i ∈ s, w i)-T*B^m)+B^m := by
    have h1 := Finset.sum_le_sum (s:=s) (fun i _=> (neg_le_abs (w i)).trans (ha i))
    rw [sum_neg_distrib,← sum_mul] at h1
    rw [pow_succ]
    linarith only [h1,mul_le_mul_of_nonneg_right h0 hp.le,hp]
  have hp1 : (∑ i ∈ s, w i) = (∑ i ∈ s, low i)+(∑ i ∈ s, mid i)*B^m := by
    rw [sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (e i) m with h|h|h
    · simp [w,low,mid,h,h.le,h.ne]
    · simp [w,low,mid,h]
    · simp [w,low,mid,not_le.mpr h,not_lt.mpr h.le,h.ne']
  by_contra! hs
  change (∑ i ∈ s, mid i)<T at hs
  have hh : 2*((∑ i ∈ s, w i)-T*B^m)+B^m < 0 := by
    rw [hp1]
    have hy : (∑ i ∈ s, mid i)+1 ≤ T := by omega
    linarith only [hb,mul_le_mul_of_nonneg_right hy hp.le]
  refine sign_sound (pow_pos hpos _) hv hh ht ⟨∑ i ∈ s, top i,?_⟩
  have h2 : (∑ i ∈ s, c i * B^(e i)) =
      (∑ i ∈ s, w i)+ B^(m+1)*(∑ i ∈ s, top i) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases le_or_gt (e i) m with h|h
    · simp [w,top,h,not_lt.mpr h]
    · simp only [w,top,if_neg (not_le.mpr h),if_pos h,zero_add]
      rw [mul_left_comm,←pow_add,Nat.add_sub_of_le h]
  rw [h2]
  ring

set_option maxRecDepth 36000 in
set_option maxHeartbeats 80000000 in
theorem single_inequality (k : ℕ) (hk : k=15) :
    ∀ W : ℕ → ℕ → ℝ, (∀ x b, W x b = W b x) →
      (∀ x : Fin (k+1), ∃ u : Fin (k+1) → ℝ, (∀ i, 0 ≤ u i) ∧
        (∀ b : Fin (k+1), W x.val b.val = ∑ i, u i * (AquilaGeneral.V k k x i b : ℝ)) ∧
        (x.val=k → 2*W 0 0 - ((k+k).choose k:ℝ) ≤ u (Fin.last k)) ∧
        (∀ i : Fin (k+1), x.val=k ∧ i.val%2 ≠ x.val%2 → u i=0)) →
      W 0 0 ≤ ((k+k).choose k:ℝ) := by
  let lane (B : ℕ) (f : ℕ → ℤ) : ℕ → ℤ :=
    Nat.rec 0 (fun r v => (B:ℤ)*v + f r)
  let jump (B h i : ℕ) (V M : ℤ) : ℤ :=
    ((B+1:ℕ):ℤ)*M-(((2*i+h+1)*B:ℕ):ℤ)*V

  let head (B h i : ℕ) (V N : ℤ) : ℤ :=
    ((B+1:ℕ):ℤ)*V+((((2*i+h+2:ℕ):ℤ)*N)/(((i+1)*(h+i+1):ℕ):ℤ))

  let judge (B k i T : ℕ) (G V : ℤ) : Bool :=
    let v : ℤ := (B^k:ℕ)
    let top : ℤ := (B^(k+1):ℕ)
    let col : ℤ := (((B+1)^(k-i):ℕ):ℤ)*V
    decide ((2*(G*col - T*v)+v) % (2*top) < top)

  let loop (B k S x : ℕ) (G : ℤ) : ℕ → ℕ → ℤ → ℤ → Bool :=
    Nat.rec (motive:=fun _ => ℕ → ℤ → ℤ → Bool) (fun _ _ _ => true) (fun _ recLoop i a b =>
      (if x=k ∧ i%2 ≠ x%2 then true else
       judge B k i (if x=k ∧ i=k then S else 0) G a) &&
      let m := jump B (k-x) i a b
      recLoop (i+1) (head B (k-x) i a m) m)

  let line (B k S x : ℕ) (g : ℕ → ℤ) : Bool :=
    loop B k S x (lane B g (k+1)) (k+1) 0 1 0

  let radius (g : ℕ → ℤ) : ℕ → ℤ :=
    Nat.rec 0 (fun m r => r + |g m|)
  let valid (B k S x : ℕ) (g : ℕ → ℤ) : Bool :=
    decide (2*((2:ℤ)^(3*k)*radius g (k+1)+S)+1 ≤ B) && line B k S x g

  let unpack (width bits b : ℕ) : ℤ :=
    (((bits >>> (width*b)) % (1 <<< width) : ℕ) : ℤ) - ((1 <<< (width-1) : ℕ) : ℤ)

  let Upper : Type := ℕ → ℕ × ℕ

  let coeff (P : Upper) (x b : ℕ) : ℤ :=
    unpack (P x).1 (P x).2 (b-x-1)

  let skew (P : Upper) (x b : ℕ) : ℤ :=
    if x<b then coeff P x b else if b<x then -coeff P b x else 0

  let addStart (S : ℕ) (P : Upper) (x b : ℕ) : ℤ :=
    skew P x b + (if x=0 ∧ b=0 then (S:ℤ) else 0)

  let simple (k S : ℕ) (P : Upper) (x : ℕ) : Bool :=
    valid (1 <<< 184) k S x (addStart S P x)

  have packed : (∃ S : ℕ, ∃ P : Upper, 0 < S ∧ ∀ x : Fin (k+1), simple k S P x.val=true) := by
    subst k
    let S : ℕ := 100000000000000

    let P (u : ℕ) : ℕ × ℕ :=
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
    refine ⟨S,P,by decide +kernel,?_⟩
    let f := simple 15 S P
    let every (m : ℕ) := Nat.rec (motive:=fun _ => Bool) true (fun i z => z && f i) m
    have ok : every 16=true := by decide +kernel
    have all (m : ℕ) (h : every m=true) (i : ℕ) (hi : i < m) : f i=true := by
      induction m with
      | zero => omega
      | succ m ih =>
        change (every m && f m)=true at h
        rw [Bool.and_eq_true] at h
        rcases (Nat.le_of_lt_succ hi).eq_or_lt with h'|h'
        · exact h'.symm ▸ h.2
        · exact ih h.1 h'
    exact fun x => all 16 ok x.val x.isLt
  clear hk
  obtain ⟨S,P,hS,h⟩ := packed
  have advance (B k S x : ℕ) (G : ℤ) (n i : ℕ) (a b : ℤ) :
      loop B k S x G (n+1) i a b =
      ((if x=k ∧ i%2 ≠ x%2 then true else
        judge B k i (if x=k ∧ i=k then S else 0) G a) &&
      let m := jump B (k-x) i a b
      loop B k S x G n (i+1) (head B (k-x) i a m) m) := rfl

  let D (a b : ℕ) (z : ℤ) : ℤ :=
    ∑ r ∈ range (a+1), (a.choose r:ℤ) * b.choose r * z^r

  let M (a b : ℕ) (z : ℤ) : ℤ :=
    ∑ r ∈ range (a+1), (r:ℤ) * ((a.choose r:ℤ) * b.choose r * z^r)

  have mult (n r : ℕ) : ((n:ℤ)+1)*n.choose r = ((n+1).choose (r+1):ℤ)*(r+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n r

  have m_local (a b r : ℕ) :
      ((r:ℤ)+1) * (((a+1).choose (r+1):ℤ)*(b+1).choose (r+1)) =
        ((r:ℤ)+1)*((a.choose (r+1):ℤ)*b.choose (r+1))+
          ((a:ℤ)+b+1-r)*((a.choose r:ℤ)*b.choose r) := by
    have hx := mult a r
    have hy := mult b r
    rw [Nat.choose_succ_succ', Nat.cast_add] at hx hy
    rw [Nat.choose_succ_succ',Nat.choose_succ_succ']
    push_cast
    linear_combination - (b.choose r:ℤ)*hx - (a.choose r:ℤ)*hy

  have d_local (a b r : ℕ) :
      ((a:ℤ)+1)*(b+1)*(((a+1).choose (r+1):ℤ)*(b+1).choose (r+1) -
        (a.choose (r+1):ℤ)*b.choose (r+1)+(a.choose r:ℤ)*b.choose r) =
        ((a:ℤ)+b+2)*((r:ℤ)+1)*(((a+1).choose (r+1):ℤ)*(b+1).choose (r+1)) := by
    have hx := mult a r
    have hy := mult b r
    rw [Nat.choose_succ_succ', Nat.cast_add] at hx hy
    rw [Nat.choose_succ_succ',Nat.choose_succ_succ']
    push_cast
    linear_combination ((b:ℤ)+1)*((b.choose r:ℤ)+b.choose (r+1))*hx +
      ((a:ℤ)+1)*((a.choose r:ℤ)+a.choose (r+1))*hy

  have m_step (a b : ℕ) (z : ℤ) :
      M (a+1) (b+1) z = (1-z)*M a b z + ((a:ℤ)+b+1)*z*D a b z := by
    have e : M a b z = ∑ r ∈ range (a+1),
        ((r:ℤ)+1) * ((a.choose (r+1):ℤ)*b.choose (r+1)*z^(r+1)) := by
      unfold M
      let h0 (r : ℕ) : ℤ := (r:ℤ) * ((a.choose r:ℤ)*b.choose r*z^r)
      have h := Finset.sum_range_succ' h0 (a+1)
      rw [sum_range_succ h0] at h
      simpa [h0,Nat.choose_succ_self] using h
    conv_lhs => unfold M; rw [sum_range_succ']
    rw [sub_mul,one_mul]
    nth_rw 1 [e]
    simp only [M,D,Nat.cast_zero,zero_mul,add_zero,Finset.mul_sum,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro r _
    push_cast
    linear_combination z^(r+1) * m_local a b r


  have d_step (a b : ℕ) (z : ℤ) :
      ((a:ℤ)+1)*(b+1)*(D (a+1) (b+1) z-(1-z)*D a b z) =
        ((a:ℤ)+b+2)*M (a+1) (b+1) z := by
    have e : D a b z = (∑ r ∈ range (a+1),
        (a.choose (r+1):ℤ)*b.choose (r+1)*z^(r+1))+1 := by
      let g (r : ℕ) : ℤ := (a.choose r:ℤ)*b.choose r*z^r
      have h := Finset.sum_range_succ' g (a+1)
      rw [sum_range_succ g] at h
      simpa only [g,D,Nat.choose_zero_right,Nat.choose_succ_self,Nat.cast_one,
        Nat.cast_zero,zero_mul,one_mul,pow_zero,add_zero] using h
    unfold M
    rw [sum_range_succ']
    have e2 : D (a+1) (b+1) z = (∑ r ∈ range (a+1),
        ((a+1).choose (r+1):ℤ)*(b+1).choose (r+1)*z^(r+1))+1 := by
      unfold D
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,pow_zero]
    rw [e2,sub_mul,one_mul]
    nth_rw 1 [e]
    have join (x y t : ℤ) : x+1-(y+1-t) = x-y+t := by ring
    rw [join]
    simp only [D,Nat.cast_zero,zero_mul,add_zero,
      Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro r _
    push_cast
    linear_combination z^(r+1) * d_local a b r

  have jump_value (B h i : ℕ) :
      jump B h i (D i (h+i) (-B)) (M i (h+i) (-B)) =
        M (i+1) (h+(i+1)) (-B) := by
    rw [← Nat.add_assoc h, m_step]
    unfold jump
    push_cast
    ring

  have head_value (B h i : ℕ) :
      head B h i (D i (h+i) (-B)) (M (i+1) (h+(i+1)) (-B)) =
        D (i+1) (h+(i+1)) (-B) := by
    rw [←Nat.add_assoc h]
    have h0 := d_step i (h+i) (-B)
    have hn : (((i+1)*(h+i+1):ℕ):ℤ) ≠ 0 := by positivity
    have he : ((2*i+h+2:ℕ):ℤ)*M (i+1) (h+i+1) (-B) =
        (((i+1)*(h+i+1):ℕ):ℤ)*(D (i+1) (h+i+1) (-B) - ((B+1:ℕ):ℤ) * D i (h+i) (-B)) := by
      push_cast at h0 ⊢
      linear_combination -h0
    unfold head
    rw [he, Int.mul_ediv_cancel_left _ hn]
    ring

  let terms (k i : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    range (i+1) ×ˢ range (k-i+1) ×ˢ range (k+1)

  let factor (k h i : ℕ) (g : ℕ → ℤ) (a : ℕ × ℕ × ℕ) : ℤ :=
    (-1:ℤ)^a.1 * i.choose a.1 * (h+i).choose a.1 *
      (k-i).choose a.2.1 * g a.2.2

  let degree (k : ℕ) (a : ℕ × ℕ × ℕ) : ℕ := a.1+a.2.1+(k-a.2.2)

  have lane_eq (B : ℕ) (g : ℕ → ℤ) (n : ℕ) :
      lane B g n = ∑ r ∈ range n, g r * (B:ℤ)^(n-1-r) := by
    induction n with
    | zero => simp [lane]
    | succ n ih =>
      change (B:ℤ)*lane B g n + g n = _
      rw [ih,sum_range_succ,Finset.mul_sum]
      congr 1
      · apply sum_congr rfl
        intro b hb
        rw [show n+1-1-b=n-1-b+1 by have := mem_range.mp hb;omega, pow_succ]; ring
      · simp

  have expand (B k h i : ℕ) (g : ℕ → ℤ) :
      (∑ a ∈ terms k i, factor k h i g a * (B:ℤ)^(degree k a)) =
        lane B g (k+1) * ((((B+1)^(k-i):ℕ):ℤ)*D i (h+i) (-B)) := by
    have h1 : (((B+1)^(k-i):ℕ):ℤ) =
        ∑ t ∈ range (k-i+1), (B:ℤ)^t*((k-i).choose t:ℤ) := by
      push_cast
      simp [add_pow]
    simp only [lane_eq]
    rw [h1,mul_comm _ (D _ _ _),mul_comm]
    simp only [D,terms,sum_product]
    rw [mul_assoc,Finset.sum_mul]
    refine sum_congr rfl fun r _=>?_
    rw [Finset.sum_mul,Finset.mul_sum]
    refine sum_congr rfl fun t _=>?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl fun b _=>?_
    rw [neg_eq_neg_one_mul (B:ℤ),mul_pow]
    simp only [factor,degree,pow_add,Nat.add_sub_cancel]
    ring

  have choose_sum (n : ℕ) :
      (∑ r ∈ range (n+1), (n.choose r:ℤ))=2^n := by
    exact_mod_cast Nat.sum_range_choose n

  have size_bound (k h i : ℕ) (g : ℕ → ℤ) (hh : h ≤ k) (hi : i ≤ k) :
      (∑ a ∈ terms k i, |factor k h i g a|) ≤ 2^(3*k)*(∑ b ∈ range (k+1), |g b|) := by
    let G := ∑ b ∈ range (k+1), |g b|
    have hG : 0 ≤ G := sum_nonneg fun _ _=>abs_nonneg _
    have hc (r : ℕ) : ((h+i).choose r:ℤ) ≤ 2^(h+i) := by
      exact_mod_cast Nat.choose_le_two_pow (h+i) r
    calc
      _ ≤ ∑ r ∈ range (i+1), ∑ t ∈ range (k-i+1), ∑ b ∈ range (k+1),
          (i.choose r:ℤ)* (2^(h+i))* (k-i).choose t * |g b| := by
        simp only [terms,sum_product]
        refine sum_le_sum fun r _=>sum_le_sum fun t _=>sum_le_sum fun b _=>?_
        simp only [factor,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_of_nonneg (Int.natCast_nonneg _)]
        gcongr
        exact hc r
      _ = (2^i * 2^(h+i) *2^(k-i))*G := by
        simp only [← Finset.mul_sum,← Finset.sum_mul,choose_sum,G]
      _ ≤ _ := by
        rw [←pow_add,←pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hG



  let weight (m h i : ℕ) (g : ℕ → ℤ) : ℤ :=
    ∑ j ∈ range (i+1), ((-1:ℤ)^j * (i.choose j:ℤ) * ((h+i).choose j:ℤ)) *
        ∑ t ∈ range (m-i+1), g (j+t) * ((m-i).choose t:ℤ)

  have isolate (k h i : ℕ) (g : ℕ → ℤ) (hi : i ≤ k) :
      (∑ x ∈ terms k i, if degree k x=k then factor k h i g x else 0) =
        weight k h i g := by
    simp only [weight,terms,Finset.sum_product,Finset.mul_sum]
    refine sum_congr rfl fun r hr=>sum_congr rfl fun t ht=>?_
    have hr0 := mem_range.mp hr
    have ht0 := mem_range.mp ht
    have hrt : r+t ≤ k := by omega
    rw [sum_eq_single (r+t)]
    · rw [if_pos (show degree k (r,t,r+t)=k by unfold degree;dsimp;omega)]
      unfold factor
      ring
    · intro b hb he
      have hb0 := mem_range.mp hb
      exact if_neg (by unfold degree;dsimp;omega)
    · intro h'
      exact (h' (mem_range.mpr (by omega))).elim

  have radius_eq (g : ℕ → ℤ) (m : ℕ) :
      radius g m = ∑ i ∈ range m, |g i| := by
    induction m with
    | zero => simp [radius]
    | succ m ih =>
      change radius g m + |g m| = _
      rw [ih,sum_range_succ]

  have handles {B k x S : ℕ} {g : ℕ → ℤ} (hx : x ≤ k)
      (h : valid B k S x g=true) (i : ℕ) (hi : i ≤ k) (hpar : ¬(x=k ∧ i%2 ≠ x%2)) :
      (if x=k ∧ i=k then (S:ℤ) else 0) ≤ weight k (k-x) i g := by
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,radius_eq,line] at h
    obtain ⟨hs,h⟩ := h
    let G := lane B g (k+1)
    let cost := if x=k ∧ i=k then S else 0
    have test (n j : ℕ) (hj : j ≤ i) (hn : i<j+n)
        (ok : loop B k S x G n j (D j (k-x+j) (-B)) (M j (k-x+j) (-B))=true) :
        judge B k i cost G (D i (k-x+i) (-B))=true := by
      induction n generalizing j with
      | zero => omega
      | succ n ih =>
        simp only [advance,Bool.and_eq_true] at ok
        rcases hj.eq_or_lt with hji|hji
        · subst j
          rw [if_neg hpar] at ok
          exact ok.1
        · have hn' := ok.2
          simp only [jump_value,head_value] at hn'
          exact ih (j+1) hji (by omega) hn'
    have hzero : D 0 (k-x+0) (-B)=1 := by simp [D]
    have mzero : M 0 (k-x+0) (-B)=0 := by simp [M]
    have comp := test (k+1) 0 (by omega) (by omega) (by rw [hzero,mzero];exact h)
    simp only [judge,G,decide_eq_true_eq] at comp
    rw [←expand] at comp
    simp only [Nat.cast_pow] at comp
    have sc : (cost:ℤ) ≤ S := by unfold cost;split <;> simp
    have hb : 1 ≤ (B:ℤ) := by
      have hnn : 0 ≤ (2:ℤ)^(3*k)*(∑ b ∈ range (k+1), |g b|) := by positivity
      omega
    have bound := size_bound k (k-x) i g (by omega) hi
    have hx2 := radix_sound _ _ _ hb _ _ (Int.natCast_nonneg cost) (by linarith only [hs,sc,bound]) comp
    rw [isolate _ _ _ _ hi] at hx2
    simpa only [cost,Nat.cast_ite,Nat.cast_zero] using hx2

  have move_sum {m i j : ℕ} (hj : j ≤ i) (hi : i ≤ m) (g : ℕ → ℤ) :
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

  /- Compute all coefficients with two short one-dimensional sums. -/
  have weight_eq (m y : ℕ) (x i : Fin (m+1)) (g : ℕ → ℤ) :
      weight m (y-x.val) i.val g =
        ∑ b : Fin (m+1),g b.val * AquilaGeneral.V m y x i b := by
    unfold weight AquilaGeneral.V
    simp_rw [Finset.mul_sum]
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

  have local_bound {m : ℕ} (W : ℕ → ℕ → ℝ)
      (rows : ∀ x : Fin (m+1), ∃ u : Fin (m+1) → ℝ, (∀ i, 0 ≤ u i) ∧
          (∀ b : Fin (m+1), W x.val b.val = ∑ i, u i * (AquilaGeneral.V m m x i b : ℝ)) ∧
          (x.val=m → 2*W 0 0 - ((m+m).choose m:ℝ) ≤ u (Fin.last m)) ∧
          (∀ i : Fin (m+1), x.val=m ∧ i.val%2 ≠ x.val%2 → u i=0))
      (x : Fin (m+1))
      (g : ℕ → ℤ) (T : ℕ) (ok : valid (1 <<< 184) m T x.val g=true) :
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
      have h := handles (Nat.le_of_lt_succ x.isLt) ok i.val (Nat.le_of_lt_succ i.isLt) e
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

  have skew_sign (P : Upper) (i j : ℕ) : skew P i j = -skew P j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [skew,h,not_lt.mpr h.le]
    · simp [skew,h]
    · simp [skew,h,not_lt.mpr h.le]

  have skew_dot (P : Upper) (W : ℕ → ℕ → ℝ) (hsym : ∀ x b, W x b=W b x) :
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
    apply le_of_mul_le_mul_left _ (show 0 < (S:ℝ) by exact_mod_cast hS)
    linarith only [hh]
  exact hd


/-- The isolated case k=14 in the merged even-range calculation. -/
theorem parent14 (d k : ℕ) (hk : k=14) (hd : k+k≤d)
    (A : (Fin (k+k) → Fin d) → ℂ) (ha : Antisymmetric A) (hn : ∑ f,‖A f‖^2=1) :
    purity A ≤ 1/((k+k).choose k:ℝ) := by
  let C : ℝ := ((k+k).choose k:ℝ)
  let P : ℝ := C^2*purity A
  have hC : 0 < C := by unfold C; exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
  obtain ⟨u,hu,hs,hP,hQ⟩ := FermionH1.H1_proof d k k (by omega) le_rfl hd A ha hn
  obtain ⟨D,L,hD,hsk,hR⟩ := AquilaKnownFinite.all_finite k k (by omega) le_rfl (by omega)
  have b := AquilaGeneral.certificate_bound D L hD hsk hR u hu hs
  change P=∑ i,u 0 i at hP
  change P^2/C ≤ u (Fin.last k) (Fin.last k) at hQ
  rw [← hP] at b
  have hle : P^2/C ≤ P := hQ.trans b
  have hh := (div_le_iff₀ hC).mp hle
  have hPC : P ≤ C := by
    by_contra! hbad
    nlinarith [mul_pos (sub_pos.mpr hbad) (lt_trans hC hbad)]
  change purity A ≤ 1/C
  apply (le_div_iff₀ hC).2
  have he : 0 ≤ C*(1-purity A*C) := by dsimp [P] at hPC; nlinarith only [hPC]
  have hh' := nonneg_of_mul_nonneg_right he hC
  linarith

set_option maxRecDepth 36000 in
set_option maxHeartbeats 80000000 in
/-- The adjacent unequal cuts through 16, with no restriction on
the number of orbitals except the given dimension lower bound. -/
theorem adjacent (d k : ℕ) (hlo : 14 ≤ k) (hhi : k ≤ 16) (hd : k+(k+1) ≤ d) :
    ∀ Ψ : (Fin (k+(k+1)) → Fin d) → ℂ, Antisymmetric Ψ →
      ∑ f, ‖Ψ f‖^2=1 → purity Ψ ≤ 1/((k+(k+1)).choose k:ℝ) := by
  refine MiddleTransfer.to_odd (k:=k) (d:=d) ?_
  have dd : k+k≤d := by omega
  by_cases h : k = 14
  · exact parent14 d k h dd
  by_cases ex : k = 16
  · exact FermionJoint.exceptional d k ex dd
  have key : k = 15 := by omega
  exact FermionJoint.single (k:=k) (d:=d) (single_inequality k key)

end OffsetCheck
end

section
open BigOperators OMA.S_fermionic_k_body_purity_slater_maximal
open private AquilaGeneral.V AquilaGeneral.R from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
namespace OMA.R_fermionic_k_body_purity_slater_maximal_R1_H3_R3

/-- Signed contraction inequalities for smaller sides 13 through 16. -/
def H1 : Prop :=
  ∀ k a : ℕ, 13 ≤ k → k ≤ 16 → k+2 ≤ a → 28 < k+a → a < 4096*k^5 →
    ∃ D : ℤ, ∃ L : Fin (k+1) → Fin (k+1) → ℤ, 0 < D ∧
      (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D*((if c=0 then 1 else 0)-(if c=Fin.last k ∧ i=Fin.last k then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin (k+1), if r.val ≤ b.val then
          (-1:ℤ)^r.val * (i.val.choose r.val : ℤ) *
            ((a-c.val+i.val).choose r.val : ℤ) * ((k-i.val).choose (b.val-r.val) : ℤ)
          else 0))

/-- Signed contraction inequalities for smaller sides 17 through 20. -/
def H2 : Prop :=
  ∀ k a : ℕ, 17 ≤ k → k ≤ 20 → k < a → 28 < k+a → a < 4096*k^5 →
    ∃ D : ℤ, ∃ L : Fin (k+1) → Fin (k+1) → ℤ, 0 < D ∧
      (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D*((if c=0 then 1 else 0)-(if c=Fin.last k ∧ i=Fin.last k then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin (k+1), if r.val ≤ b.val then
          (-1:ℤ)^r.val * (i.val.choose r.val : ℤ) *
            ((a-c.val+i.val).choose r.val : ℤ) * ((k-i.val).choose (b.val-r.val) : ℤ)
          else 0))

/-- Signed contraction inequalities for smaller sides 21 through 29. -/
def H3 : Prop :=
  ∀ k a : ℕ, 21 ≤ k → k ≤ 29 → k < a → 28 < k+a → a < 4096*k^5 →
    ∃ D : ℤ, ∃ L : Fin (k+1) → Fin (k+1) → ℤ, 0 < D ∧
      (∀ c b, L c b = -L b c) ∧
      (∀ c i, 0 ≤ D*((if c=0 then 1 else 0)-(if c=Fin.last k ∧ i=Fin.last k then 1 else 0)) +
        ∑ b, L c b * (∑ r : Fin (k+1), if r.val ≤ b.val then
          (-1:ℤ)^r.val * (i.val.choose r.val : ℤ) *
            ((a-c.val+i.val).choose r.val : ℤ) * ((k-i.val).choose (b.val-r.val) : ℤ)
          else 0))

/-- All remaining unequal cuts from 30 onward. -/
def H4 : Prop :=
  ∀ d k a : ℕ, 30 ≤ k → k < a → a < 4096*k^5 → k+a ≤ d →
    ∀ Ψ : (Fin (k+a) → Fin d) → ℂ, Antisymmetric Ψ →
      ∑ f, ‖Ψ f‖^2=1 → purity Ψ ≤ 1 / ((k+a).choose k : ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_fermionic_k_body_purity_slater_maximal_R1.H3 := by
  intro h₁ h₂ h₃ h₄ d k a hk ha ht hupper hd Ψ hΨ hn
  by_cases adj : a=k+1 ∧ k≤16
  · obtain ⟨rfl,hk'⟩ := adj
    exact OffsetCheck.adjacent d k (by omega) hk' hd Ψ hΨ hn
  by_cases top : 30 ≤ k
  · exact h₄ d k a top ha hupper hd Ψ hΨ hn
  have gap : k ≤ 16 → k+2 ≤ a := by omega
  have hc : ∃ D : ℤ, ∃ L : Fin (k+1) → Fin (k+1) → ℤ, 0 < D ∧
      (∀ c b, L c b = -L b c) ∧ (∀ c i, 0 ≤ AquilaGeneral.R k a D L c i) := by
    by_cases lo : k ≤ 16
    · exact h₁ k a hk lo (gap (by omega)) ht hupper
    by_cases mid : k ≤ 20
    · exact h₂ k a (by omega) mid ha ht hupper
    exact h₃ k a (by omega) (by omega) ha ht hupper
  let C : ℝ := ((k+a).choose k : ℝ)
  obtain ⟨D,L,hD,hL,hR⟩ := hc
  obtain ⟨u,hu,hs,hsum,hsq⟩ := FermionH1.H1_proof d k a (by omega) ha.le hd Ψ hΨ hn
  have hC : 0 < C := by
    dsimp [C]
    exact_mod_cast Nat.choose_pos (by omega : k ≤ k+a)
  have h := AquilaGeneral.middle_cut_bound D L hD hL hR u hu hs C
    (C^2 * purity Ψ) hC hsum hsq
  apply (le_div_iff₀ hC).2
  show purity Ψ * C ≤ 1
  apply le_of_mul_le_mul_right _ hC
  linarith only [h]

end OMA.R_fermionic_k_body_purity_slater_maximal_R1_H3_R3
end

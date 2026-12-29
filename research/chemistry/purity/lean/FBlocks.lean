import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1

/-!
# Joint three-copy inequalities for fermionic purity
@bigdog69-lab with OpenAI Codex (GPT-6), December 2026.
Adapted from Aquila §8, https://hexagonmath.org/2612.05730 and the
merged parent by @mrjohnson27 (Apache 2.0). Thanks to @retiredrats
for the parity observation on the desk.
The joint certificate uses all three symmetries, pairing expansions
across distinct anchored matrices. The coefficients are verified in
the Lean kernel. No numerical optimizer is required to check them.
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

import FBlocks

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
    letI : Nonempty (JohnsonGenerating.Vertex (k+m) k) := ⟨base⟩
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
    have hr : (-1:ℂ)^a = (((-1:ℝ)^a:ℝ):ℂ) := by push_cast <;> rfl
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
#print axioms FermionJoint.parameters

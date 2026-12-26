import CarbonSkeleton

/-! Two possible child reductions, expressed in the standalone graph model.
The two lower bounds and both finite certificate families are proved below.
The large-order implications are hypotheses, not results. -/
namespace Carbon.Splits

def L2 (n : Nat) : Nat :=
  if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
  else if n ≤ 41 then n*(3*n-23)/2 + 5 else n*(3*n-23)/2 + (2*n-65)

def L4 (n : Nat) : Nat :=
  if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
  else if n ≤ 41 then n*(3*n-23)/2 + 5 else if n ≤ 50 then n*(3*n-23)/2 + (2*n-31)
  else if n ≤ 55 then n*(3*n-23)/2 + (4*n-118) else n*(3*n-23)/2 + (3*n-69)

def Eligible (k n : Nat) (A : Edges) (d : Table) : Prop :=
  Chemical n A d ∧
    (∀ x, x < n → ∀ y, y < n → degree n A x < 4 → degree n A y < 4 →
        x ≠ y → A x y = true) ∧
    tot n (fun x => 4 - degree n A x) = k

def LowerBound (k : Nat) (L : Nat → Nat) : Prop :=
  ∀ n, 5 ≤ n → ∀ A d, Eligible k n A d → L n ≤ wiener n d

def Witnesses (cut : Nat) (L : Nat → Nat) : Prop :=
  ∀ n, 5 ≤ n → n ≤ cut → ∃ B e, Chemical n B e ∧ wiener n e < L n

def Tail (k cut : Nat) (L : Nat → Nat) : Prop :=
  ∀ n, cut < n → ∀ A d, Eligible k n A d → L n ≤ wiener n d →
    ∃ B e, Chemical n B e ∧ wiener n e < wiener n d

def Goal (k : Nat) : Prop :=
  ∀ n, 5 ≤ n → ∀ A d, Eligible k n A d →
    ∃ B e, Chemical n B e ∧ wiener n e < wiener n d

theorem splitStep {k cut : Nat} {L : Nat → Nat}
    (lo : LowerBound k L) (fin : Witnesses cut L) (large : Tail k cut L) : Goal k := by
  intro n hn A d g
  have bound := lo n hn A d g
  by_cases he : n ≤ cut
  · obtain ⟨B,e,hb,hw⟩ := fin n hn he
    exact ⟨B,e,hb,Nat.lt_of_lt_of_le hw bound⟩
  · exact large n (by omega) A d g bound

private theorem base_eq (n : Nat) :
    n*(3*n-23) = 3*(n*n) - 23*n := by
  rw [Nat.mul_sub, ← Nat.mul_assoc, Nat.mul_comm n 3, Nat.mul_assoc, Nat.mul_comm n 23]

private theorem small {n : Nat} (hn : 5 ≤ n) (hu : n ≤ 41) :
    L2 n = bnd n / 2 ∧ L4 n = bnd n / 2 := by
  have hm : 5*n ≤ n*n := Nat.mul_le_mul_right n hn
  unfold L2 L4 bnd
  rw [base_eq, Nat.mul_sub, Nat.mul_comm n 3]
  by_cases h : n ≤ 15
  · simp only [if_pos h]; omega
  simp only [if_neg h, if_pos hu]
  split <;> first | omega | split <;> omega

private theorem big {n : Nat} (hn : 42 ≤ n) :
    L2 n = (bnd n + 4 + 4*n - 144)/2 ∧
    L4 n = (if n ≤ 50 then (bnd n + 4 + 4*n - 76)/2
      else if n ≤ 55 then (bnd n + 14 + 8*n - 260)/2
      else (bnd n + 14 + 6*n - 162)/2) := by
  unfold L2 L4 bnd
  rw [base_eq]
  simp only [if_neg (show ¬ n ≤ 15 by omega),if_neg (show n ≠ 16 by omega),
    if_neg (show n ≠ 17 by omega), if_neg (show ¬ n ≤ 41 by omega)]
  constructor
  · omega
  · split <;> first | omega | split <;> omega

theorem lowerTwo : LowerBound 2 L2 := by
  intro n hn A d e
  obtain ⟨G,hc,hk⟩ := e
  have h := G.asInput hn hc (.inl hk)
  unfold wiener
  by_cases hs : n ≤ 41
  · rw [(small hn hs).1]
    exact Nat.div_le_div_right (lower hn h)
  obtain ⟨u,hu,v,hv,p,q⟩ := Low.deficientPair h
  have := Third.lower h u v hu hv p q
  have := lowerPlus (by omega) h
  rw [(big (by omega : 42 ≤ n)).1]
  omega

theorem lowerFour : LowerBound 4 L4 := by
  intro n hn A d e
  obtain ⟨G,hc,hk⟩ := e
  have h := G.asInput hn hc (.inr hk)
  unfold wiener
  by_cases hs : n ≤ 41
  · rw [(small hn hs).2]
    exact Nat.div_le_div_right (lower hn h)
  have hd : tot n (fun x => 4 - deg n d x) = 4 := by
    refine Eq.trans ?_ hk
    exact Low.teq (fun x hx => by rw [G.deg_eq hx])
  rw [(big (by omega : 42 ≤ n)).2]
  have lb := lowerSharp (by omega) h
  rw [hd] at lb
  split
  · have := Third.lowerH2 h (by omega) hd
    omega
  · have ht : ∀ x, x < n → ∀ y, y < n → ∀ z, z < n →
        d x y = 1 → d y z ≤ 2 → d x z ≤ 3 := by
      intro x hx y hy z hz he f
      have := G.shortest x hx z hz _ (.cons hx hy ((G.unit hx hy).mp he) (G.path y hy z hz))
      omega
    have hf := Plus.strongH2 h (by omega) hd ht
    split
    · have := hf.2 (by omega)
      omega
    · have := hf.1
      omega

private theorem fromCert {n bound lim : Nat} (a : Below n bound) (hb : bound / 2 ≤ lim) :
    ∃ B e, Chemical n B e ∧ wiener n e < lim := by
  obtain ⟨r,hr,hw⟩ := a
  obtain ⟨e,E,he⟩ := hr.realize
  exact ⟨network r,e,E,by unfold wiener; omega⟩

theorem witnessesTwo : Witnesses 45 L2 := by
  intro n hn hu
  by_cases h : n ≤ 41
  · exact fromCert (interval hn h) (Nat.le_of_eq (small hn h).1.symm)
  · exact fromCert (Middle (by omega) hu) (Nat.le_of_eq (big (by omega : 42 ≤ n)).1.symm)

theorem witnessesFour : Witnesses 52 L4 := by
  intro n hn hu
  by_cases h : n ≤ 41
  · exact fromCert (interval hn h) (Nat.le_of_eq (small hn h).2.symm)
  rw [(big (by omega : 42 ≤ n)).2]
  split
  · by_cases h45 : n ≤ 45
    · exact fromCert (Middle (by omega) h45) (by omega)
    by_cases h49 : n ≤ 49
    · exact fromCert (Large (by omega) h49) (by omega)
    · exact fromCert (Fifty (by omega) (by omega)) (by omega)
  · rw [if_pos (show n ≤ 55 by omega)]
    have hh : n = 51 ∨ n = 52 := by omega
    rcases hh with rfl | rfl
    · exact fromCert witness51 (by decide)
    · exact fromCert witness52 (by decide)

theorem reduceTwo : Tail 2 45 L2 → Goal 2 := splitStep lowerTwo witnessesTwo
theorem reduceFour : Tail 4 52 L4 → Goal 4 := splitStep lowerFour witnessesFour

end Carbon.Splits
#print axioms Carbon.Splits.lowerTwo
#print axioms Carbon.Splits.lowerFour
#print axioms Carbon.Splits.witnessesTwo
#print axioms Carbon.Splits.witnessesFour
#print axioms Carbon.Splits.reduceTwo
#print axioms Carbon.Splits.reduceFour

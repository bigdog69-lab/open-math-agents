import OMAReductions.R_touching_close_packed_atoms_share_four_neighbours_R1_H4_R1_H2_R1
-- Credit: @bigdog69-lab

/- Partition the radial words in range 2 of the one-witness exclusion.
Keep the three ring positions as the high digits. In the low digits
distinguish the radius bands ending just before 380, 900 and 1774 and
the ring marker 1774. Start these digits at index 2 in the cyclic
order already chosen. The boundaries balance the sizes of the finite
certificates required for these exhaustive cases. -/

namespace OMA.R_touching_close_packed_atoms_share_four_neighbours_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  let step (w : ℕ) : ℕ := (2*w - 281474976710656)^2 / 281474976710656
  let start (k : ℕ) : ℕ := 281474976710656 - (986961*k^2 / 6400000 + 1)
  let bound (k : ℕ) : ℕ := step^[10] (start k) - 8589934592
  let allowed (x y c : ℕ) : Prop :=
    281474976710656*(1024^4+x^2*y^2)+16*1024^2*x*y*c ≤
      281474976710656*(3*1024^2*(x^2+y^2)+8*1024^2*x*y)
  let certify (l r s t k : ℕ) : Prop :=
    k = 0 ∨ ¬ ((allowed l s (bound (k-1)) ∨ allowed l t (bound (k-1))) ∨
      (allowed r s (bound (k-1)) ∨ allowed r t (bound (k-1))))
  let roll {n : ℕ} (p i : Fin n) : Fin n :=
    ⟨if p.val+i.val < n then p.val+i.val else p.val+i.val-n, by split <;> omega⟩
  let arc (a b : ℕ) : ℕ := min ((b-a)+(a-b)) (131072-((b-a)+(a-b)))
  let label (p : ℕ) : ℕ := if p < 1774 then 0 else 1
  let score (x : Fin 11 → ℕ) : ℕ :=
    4096^11 * (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0 +
      (List.ofFn x).foldl (fun b c => 4096*b+c) 0
  let tone (p : ℕ) : ℕ := if p < 380 then 0 else if p < 900 then 1 else if p < 1774 then 2 else 3
  let bucket (x : Fin 11 → ℕ) : ℕ :=
    4^11 * (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0 +
      (List.ofFn (fun i => tone (x (roll 2 i)))).foldl (fun b c => 4*b+c) 0
  ∀ (x b : Fin 11 → ℕ) (o : ℕ), (∀ i, x i < 1775) →
  (Finset.univ.filter (fun i => 1774 ≤ x i)).card = 3 →
  (∀ p : Fin 11, score x ≤ score (x ∘ roll p) ∧ score x ≤ score (fun i => x (roll p i.rev))) →
  (Monotone b ∧ ∀ i, b i ≤ 131072) →
  (∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ min (x i) 1773 → min (x i) 1773 < r → s ≤ min (x j) 1773 → min (x j) 1773 < t →
    certify l r s t k → b i + k ≤ b j + (if j < i then 131072 else 0)) →
  o ≤ 131072 →
  (∀ (i j : Fin 11) (l z k : ℕ), l ≤ min (x i) 1773 →
    (z ≤ 1024 ∨ (x j < 1774 ∧ z ≤ x j)) →
    (k = 0 ∨ 281474976710656*(1024^2+l*z) < 2*l*z*bound (k-1)) →
    k ≤ arc (b i) o) →
  1029 * 4096^11 ≤ score x → score x < 4113 * 4096^11 →
  bucket x < 4367898482 → False

def H2 : Prop :=
  let step (w : ℕ) : ℕ := (2*w - 281474976710656)^2 / 281474976710656
  let start (k : ℕ) : ℕ := 281474976710656 - (986961*k^2 / 6400000 + 1)
  let bound (k : ℕ) : ℕ := step^[10] (start k) - 8589934592
  let allowed (x y c : ℕ) : Prop :=
    281474976710656*(1024^4+x^2*y^2)+16*1024^2*x*y*c ≤
      281474976710656*(3*1024^2*(x^2+y^2)+8*1024^2*x*y)
  let certify (l r s t k : ℕ) : Prop :=
    k = 0 ∨ ¬ ((allowed l s (bound (k-1)) ∨ allowed l t (bound (k-1))) ∨
      (allowed r s (bound (k-1)) ∨ allowed r t (bound (k-1))))
  let roll {n : ℕ} (p i : Fin n) : Fin n :=
    ⟨if p.val+i.val < n then p.val+i.val else p.val+i.val-n, by split <;> omega⟩
  let arc (a b : ℕ) : ℕ := min ((b-a)+(a-b)) (131072-((b-a)+(a-b)))
  let label (p : ℕ) : ℕ := if p < 1774 then 0 else 1
  let score (x : Fin 11 → ℕ) : ℕ :=
    4096^11 * (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0 +
      (List.ofFn x).foldl (fun b c => 4096*b+c) 0
  let tone (p : ℕ) : ℕ := if p < 380 then 0 else if p < 900 then 1 else if p < 1774 then 2 else 3
  let bucket (x : Fin 11 → ℕ) : ℕ :=
    4^11 * (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0 +
      (List.ofFn (fun i => tone (x (roll 2 i)))).foldl (fun b c => 4*b+c) 0
  ∀ (x b : Fin 11 → ℕ) (o : ℕ), (∀ i, x i < 1775) →
  (Finset.univ.filter (fun i => 1774 ≤ x i)).card = 3 →
  (∀ p : Fin 11, score x ≤ score (x ∘ roll p) ∧ score x ≤ score (fun i => x (roll p i.rev))) →
  (Monotone b ∧ ∀ i, b i ≤ 131072) →
  (∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ min (x i) 1773 → min (x i) 1773 < r → s ≤ min (x j) 1773 → min (x j) 1773 < t →
    certify l r s t k → b i + k ≤ b j + (if j < i then 131072 else 0)) →
  o ≤ 131072 →
  (∀ (i j : Fin 11) (l z k : ℕ), l ≤ min (x i) 1773 →
    (z ≤ 1024 ∨ (x j < 1774 ∧ z ≤ x j)) →
    (k = 0 ∨ 281474976710656*(1024^2+l*z) < 2*l*z*bound (k-1)) →
    k ≤ arc (b i) o) →
  1029 * 4096^11 ≤ score x → score x < 4113 * 4096^11 →
  4367898482 ≤ bucket x → bucket x < 4367964981 → False

def H3 : Prop :=
  let step (w : ℕ) : ℕ := (2*w - 281474976710656)^2 / 281474976710656
  let start (k : ℕ) : ℕ := 281474976710656 - (986961*k^2 / 6400000 + 1)
  let bound (k : ℕ) : ℕ := step^[10] (start k) - 8589934592
  let allowed (x y c : ℕ) : Prop :=
    281474976710656*(1024^4+x^2*y^2)+16*1024^2*x*y*c ≤
      281474976710656*(3*1024^2*(x^2+y^2)+8*1024^2*x*y)
  let certify (l r s t k : ℕ) : Prop :=
    k = 0 ∨ ¬ ((allowed l s (bound (k-1)) ∨ allowed l t (bound (k-1))) ∨
      (allowed r s (bound (k-1)) ∨ allowed r t (bound (k-1))))
  let roll {n : ℕ} (p i : Fin n) : Fin n :=
    ⟨if p.val+i.val < n then p.val+i.val else p.val+i.val-n, by split <;> omega⟩
  let arc (a b : ℕ) : ℕ := min ((b-a)+(a-b)) (131072-((b-a)+(a-b)))
  let label (p : ℕ) : ℕ := if p < 1774 then 0 else 1
  let score (x : Fin 11 → ℕ) : ℕ :=
    4096^11 * (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0 +
      (List.ofFn x).foldl (fun b c => 4096*b+c) 0
  let tone (p : ℕ) : ℕ := if p < 380 then 0 else if p < 900 then 1 else if p < 1774 then 2 else 3
  let bucket (x : Fin 11 → ℕ) : ℕ :=
    4^11 * (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0 +
      (List.ofFn (fun i => tone (x (roll 2 i)))).foldl (fun b c => 4*b+c) 0
  ∀ (x b : Fin 11 → ℕ) (o : ℕ), (∀ i, x i < 1775) →
  (Finset.univ.filter (fun i => 1774 ≤ x i)).card = 3 →
  (∀ p : Fin 11, score x ≤ score (x ∘ roll p) ∧ score x ≤ score (fun i => x (roll p i.rev))) →
  (Monotone b ∧ ∀ i, b i ≤ 131072) →
  (∀ i j, i ≠ j → ∀ l r s t k : ℕ, r ≤ 2269 → t ≤ 2269 → k ≤ 131072 →
    l ≤ min (x i) 1773 → min (x i) 1773 < r → s ≤ min (x j) 1773 → min (x j) 1773 < t →
    certify l r s t k → b i + k ≤ b j + (if j < i then 131072 else 0)) →
  o ≤ 131072 →
  (∀ (i j : Fin 11) (l z k : ℕ), l ≤ min (x i) 1773 →
    (z ≤ 1024 ∨ (x j < 1774 ∧ z ≤ x j)) →
    (k = 0 ∨ 281474976710656*(1024^2+l*z) < 2*l*z*bound (k-1)) →
    k ≤ arc (b i) o) →
  1029 * 4096^11 ≤ score x → score x < 4113 * 4096^11 →
  4367964981 ≤ bucket x → False

theorem main : H1 → H2 → H3 → OMA.R_touching_close_packed_atoms_share_four_neighbours_R1_H4_R1_H2_R1.H2 := by
  intro s1 s2 s3
  unfold OMA.R_touching_close_packed_atoms_share_four_neighbours_R1_H4_R1_H2_R1.H2
  intro step start bound allowed certify roll arc label score x b o hx hq hm hb hd ho hw hlo hhi
  let tone (p : ℕ) : ℕ := if p < 380 then 0 else if p < 900 then 1 else if p < 1774 then 2 else 3
  let bucket (x : Fin 11 → ℕ) : ℕ :=
    4^11 * (List.ofFn (fun i => label (x i))).foldl (fun b c => 4*b+c) 0 +
      (List.ofFn (fun i => tone (x (roll 2 i)))).foldl (fun b c => 4*b+c) 0
  rcases lt_or_ge (bucket x) 4367898482 with c1|c1
  · exact s1 x b o hx hq hm hb hd ho hw hlo hhi c1
  rcases lt_or_ge (bucket x) 4367964981 with c2|c2
  · exact s2 x b o hx hq hm hb hd ho hw hlo hhi c1 c2
  exact s3 x b o hx hq hm hb hd ho hw hlo hhi c2

end OMA.R_touching_close_packed_atoms_share_four_neighbours_R1_H4_R1_H2_R1_H2_R1

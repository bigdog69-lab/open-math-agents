import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic.IntervalCases

/-!
# Finite regularity of chemical graphs minimizing the Wiener index

Prepared for Left to Solve by @bigdog69-lab.
Adapted from the Apache-2.0 sources in lefttosolve2/open-math-agents
at 888df4502624e49a73c074604788219f29d2346b.
Statement definitions by @vmancier. The clique lemma, deficit dichotomy
and their supporting lemmas are by @mrjohnson27, PR 363827.
Changes include narrower imports, replacing the question with a finite
theorem, adding lower bounds for both deficit cases and constructing
finite witnesses. This file includes no unproved version of the question.
For previous work see Ke, DOI 10.5281/zenodo.25622437. Orders 37 to 41
use Prizmic's graph data as detailed in the accompanying README.
-/
namespace OMA.S_chemical_graph_minimum_wiener_index_four_regular

/-- The Wiener index: the sum of the distances over all unordered pairs of vertices (half the sum over
ordered pairs). -/
noncomputable def wiener {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := (∑ u, ∑ v, G.dist u v) / 2

/-- A chemical graph: finite, connected, simple, with maximum degree at most 4. -/
def Chemical {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact G.Connected ∧ ∀ v, G.degree v ≤ 4

end OMA.S_chemical_graph_minimum_wiener_index_four_regular


/-! Credit: @mrjohnson27
    The deficient vertices form a clique (Knor–Škrekovski–Tepeh,
    MATCH 81 (2019) 119–132, Proposition 6; arXiv:2303.11405 Observation 3).
    Prove it from the exact Wiener
    index encoding, then reduce to one, two, or three deficient vertices.
    Their degree sum has even total deficiency by handshaking. -/

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1

open SimpleGraph
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open scoped BigOperators
noncomputable section
open Classical

private theorem degree_sup_edge_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (a b x : Fin n) (hab : a ≠ b) :
    (G ⊔ edge a b).degree x ≤ G.degree x + (if x = a ∨ x = b then 1 else 0) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_sup]
  by_cases ha : x = a
  · subst x
    have he : (edge a b).neighborFinset a = {b} := by
      ext y
      simp [mem_neighborFinset, edge_adj, hab, eq_comm]; aesop
    rw [he, if_pos (Or.inl rfl)]
    exact (Finset.card_union_le _ _).trans_eq (by simp)
  by_cases hb : x = b
  · subst x
    have he : (edge a b).neighborFinset b = {a} := by
      ext y
      simp [mem_neighborFinset, edge_adj, hab.symm, eq_comm]; aesop
    rw [he, if_pos (Or.inr rfl)]
    exact (Finset.card_union_le _ _).trans_eq (by simp)
  · have he : (edge a b).neighborFinset x = ∅ := by
      ext y
      simp [mem_neighborFinset, edge_adj, ha, hb]
    simp [he, ha, hb]

private theorem sum_gap_at {α : Type} [Fintype α] (f g : α → ℕ) (x : α)
    (h : ∀ y, f y ≤ g y) (hx : f x + 1 ≤ g x) :
    (∑ y, f y) + 1 ≤ ∑ y, g y := by
  have hrest : (∑ y ∈ Finset.univ.erase x, f y) ≤
      ∑ y ∈ Finset.univ.erase x, g y := Finset.sum_le_sum fun y _ => h y
  have hf := Finset.sum_erase_add Finset.univ f (Finset.mem_univ x)
  have hg := Finset.sum_erase_add Finset.univ g (Finset.mem_univ x)
  omega

private theorem wiener_strict_sup_edge {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (a b : Fin n) (hab : a ≠ b) (hna : ¬G.Adj a b) :
    wiener (G ⊔ edge a b) < wiener G := by
  let H := G ⊔ edge a b
  have hle : G ≤ H := le_sup_left
  have hdist : ∀ u v, H.dist u v ≤ G.dist u v :=
    fun u v => (hconn u v).dist_anti hle
  have hd : H.dist a b + 1 ≤ G.dist a b := by
    have hha : H.Adj a b := Or.inr <| (edge_adj a b a b).mpr ⟨Or.inl ⟨rfl,rfl⟩,hab⟩
    rw [dist_eq_one_iff_adj.mpr hha]
    exact hconn.one_lt_dist_of_ne_of_not_adj hab hna
  have hdb : H.dist b a + 1 ≤ G.dist b a := by
    rw [SimpleGraph.dist_comm (G:=H) (u:=b) (v:=a), SimpleGraph.dist_comm (G:=G) (u:=b) (v:=a)]
    exact hd
  let f : Fin n → ℕ := fun u => ∑ v, H.dist u v
  let g : Fin n → ℕ := fun u => ∑ v, G.dist u v
  have hrow : ∀ u, f u ≤ g u := fun u => Finset.sum_le_sum fun v _ => hdist u v
  have ha : f a + 1 ≤ g a := sum_gap_at _ _ b (hdist a) hd
  have hb : f b + 1 ≤ g b := sum_gap_at _ _ a (hdist b) hdb
  have hrows : ∀ u, f u + (if u = a ∨ u = b then 1 else 0) ≤ g u := by
    intro u
    split_ifs with hu
    · rcases hu with rfl|rfl <;> assumption
    · simpa using hrow u
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun u _ => hrows u
  rw [Finset.sum_add_distrib] at hs
  have hcount : (∑ u : Fin n, if u = a ∨ u = b then (1:ℕ) else 0) = 2 := by
    have h : (Finset.univ.filter fun u : Fin n => u = a ∨ u = b) = {a,b} := by
      ext u; simp
    rw [← Finset.sum_filter, h]
    simp [hab]
  rw [hcount] at hs
  change (∑ u, f u) / 2 < (∑ u, g u) / 2
  omega

private theorem deficient_clique {n : ℕ} (G : SimpleGraph (Fin n))
    (hc : Chemical G) (hmin : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H)
    (a b : Fin n) (ha : G.degree a < 4) (hb : G.degree b < 4) (hab : a ≠ b) :
    G.Adj a b := by
  by_contra hna
  let H := G ⊔ edge a b
  have hH : Chemical H := by
    refine ⟨hc.1.mono le_sup_left, ?_⟩
    intro x
    have h : H.degree x ≤ G.degree x + (if x = a ∨ x = b then 1 else 0) := by
      unfold H
      convert degree_sup_edge_bound G a b x hab using 1
    have hdegree : H.degree x ≤ 4 := by
      split_ifs at h with hx
      · rcases hx with rfl | rfl <;> omega
      · have hm := hc.2 x
        omega
    convert hdegree using 1
    exact congrArg (fun i : Fintype (H.neighborSet x) => @SimpleGraph.degree _ H x i)
      (Subsingleton.elim _ _)
  exact (not_lt_of_ge (hmin H hH)) (wiener_strict_sup_edge G hc.1 a b hab hna)

private theorem closed_finset_eq_univ {n : ℕ} (G : SimpleGraph (Fin n))
    (hconn : G.Connected) (S : Finset (Fin n)) (hne : S.Nonempty)
    (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) :
    S = Finset.univ := by
  obtain ⟨w,hw⟩ := hne
  apply Finset.eq_univ_of_forall
  intro v
  have h := (reachable_iff_reflTransGen w v).mp (hconn w v)
  induction h with
  | refl => exact hw
  | tail _ e ih => exact hclosed _ ih _ e

private theorem deficient_size {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n))
    (hc : Chemical G) (S : Finset (Fin n))
    (hmem : ∀ x, x ∈ S ↔ G.degree x < 4)
    (hcl : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    S.card ≤ 3 := by
  by_contra hbig
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsubset : ∀ u ∈ S, S.erase u ⊆ G.neighborFinset u := by
    intro u hu v hv
    exact (G.mem_neighborFinset u v).mpr (hcl u hu v (Finset.mem_of_mem_erase hv)
      (Finset.ne_of_mem_erase hv).symm)
  have hdeg : ∀ u ∈ S, S.card - 1 ≤ G.degree u := by
    intro u hu
    have h := Finset.card_le_card (hsubset u hu)
    simpa [Finset.card_erase_of_mem hu, card_neighborFinset_eq_degree] using h
  obtain ⟨u,hu⟩ := hne
  have hdu := (hmem u).mp hu
  have hcu := hdeg u hu
  have hsize : S.card = 4 := by omega
  have hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S := by
    intro w hw v hv
    have hd := (hmem w).mp hw
    have hde := hdeg w hw
    have he : S.erase w = G.neighborFinset w := by
      apply Finset.eq_of_subset_of_card_le (hsubset w hw)
      rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem hw]
      omega
    have hv' : v ∈ S.erase w := he ▸ (G.mem_neighborFinset w v).mpr hv
    exact Finset.mem_of_mem_erase hv'
  have hfull := closed_finset_eq_univ G hc.1 S ⟨u,hu⟩ hclosed
  rw [hfull, Finset.card_univ, Fintype.card_fin] at hsize
  omega

/-- A nonempty clique of deficient vertices has total deficiency two or four.
Evenness comes from the handshaking lemma, and connectedness supplies
at least one edge leaving the proper clique. -/
private theorem deficit_two_or_four {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n))
    (hc : Chemical G) (S : Finset (Fin n)) (hne : S.Nonempty)
    (hmem : ∀ x, x ∈ S ↔ G.degree x < 4)
    (hcl : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    (∑ v, (4 - G.degree v)) = 2 ∨ (∑ v, (4 - G.degree v)) = 4 := by
  have hs := deficient_size hn G hc S hmem hcl
  have hp : 0 < S.card := Finset.card_pos.mpr hne
  have hproper : S ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hs
    omega
  have hcross : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
    by_contra hn
    push Not at hn
    apply hproper
    apply closed_finset_eq_univ G hc.1 S hne
    intro u hu v hv
    by_contra hv'
    exact hn u hu v hv' hv
  have hsubset : ∀ u ∈ S, S.erase u ⊆ G.neighborFinset u := by
    intro u hu v hv
    exact (G.mem_neighborFinset u v).mpr (hcl u hu v (Finset.mem_of_mem_erase hv)
      (Finset.ne_of_mem_erase hv).symm)
  have hdeg : ∀ u ∈ S, S.card - 1 ≤ G.degree u := by
    intro u hu
    have h := Finset.card_le_card (hsubset u hu)
    simpa [Finset.card_erase_of_mem hu, card_neighborFinset_eq_degree] using h
  obtain ⟨u,hu,v,hv,hadj⟩ := hcross
  have hdu : S.card ≤ G.degree u := by
    have hss : insert v (S.erase u) ⊆ G.neighborFinset u := by
      intro w hw
      rcases Finset.mem_insert.mp hw with he|hw
      · rw [he]
        exact (G.mem_neighborFinset u v).mpr hadj
      · exact hsubset u hu hw
    have hv' : v ∉ S.erase u := fun he => hv (Finset.mem_of_mem_erase he)
    have h := Finset.card_le_card hss
    rw [Finset.card_insert_of_notMem hv', Finset.card_erase_of_mem hu,
      card_neighborFinset_eq_degree] at h
    omega
  have hbound : ∀ w ∈ S, 4 - G.degree w ≤ 5 - S.card := by
    intro w hw
    have h := hdeg w hw
    omega
  have hstrict : 4 - G.degree u < 5 - S.card := by omega
  have htotal : (∑ w ∈ S, (4 - G.degree w)) < S.card * (5 - S.card) := by
    have h := Finset.sum_lt_sum hbound ⟨u,hu,hstrict⟩
    simpa using h
  have hsum : (∑ w ∈ S, (4 - G.degree w)) = ∑ w, (4 - G.degree w) := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro w _ hw
    have h := hc.2 w
    have hn : ¬ G.degree w < 4 := fun hlt => hw ((hmem w).mpr hlt)
    omega
  have hupper : S.card * (5 - S.card) ≤ 6 := by
    interval_cases h : S.card <;> omega
  have hpositive : 0 < ∑ w, (4 - G.degree w) := by
    have h := (hmem u).mp hu
    have hl := Finset.single_le_sum (f := fun w => 4-G.degree w)
      (fun w _ => Nat.zero_le _) (Finset.mem_univ u)
    omega
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum' : (∑ w, (4 - G.degree w)) + (∑ w, G.degree w) = 4 * n := by
    rw [← Finset.sum_add_distrib]
    have h : ∀ w : Fin n, (4 - G.degree w) + G.degree w = 4 :=
      fun w => Nat.sub_add_cancel (hc.2 w)
    simp [h, Nat.mul_comm]
  rw [hsum] at htotal
  omega

/-- Case of exactly one missing bond: the total valence deficit is two.
The deficient vertices form a clique, hence either one degree-two vertex
or two adjacent degree-three vertices. -/
def H1 : Prop := ∀ (n : ℕ), 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
  (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
  (∑ v, (4 - G.degree v)) = 2 →
  ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

/-- Case of exactly two missing bonds: the total valence deficit is four.
The deficient clique has at most three vertices (in fact the degree
multisets are {1,3}, {2,2}, or {2,3,3}). -/
def H2 : Prop := ∀ (n : ℕ), 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
  (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
  (∑ v, (4 - G.degree v)) = 4 →
  ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

end
end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1

/- The statements of the four intermediate results. -/
namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R1

open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open scoped BigOperators
open Classical

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
    (∑ v, (4 - G.degree v)) = 2 →
    (if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3*n - 23) / 2) + 5 else (n * (3*n - 23) / 2) + (2*n - 65)) ≤ wiener G

def H2 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 45 →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < (if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3*n - 23) / 2) + 5 else (n * (3*n - 23) / 2) + (2*n - 65))

end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R1

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1

open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open scoped BigOperators
open Classical

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
    (∑ v, (4 - G.degree v)) = 4 →
    (if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3*n - 23) / 2) + 5 else if n ≤ 50 then (n * (3*n - 23) / 2) + (2*n - 31)
      else if n ≤ 55 then (n * (3*n - 23) / 2) + (4*n - 118)
      else (n * (3*n - 23) / 2) + (3*n - 69)) ≤ wiener G

def H2 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 52 →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < (if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
      else if n ≤ 41 then (n * (3*n - 23) / 2) + 5 else if n ≤ 50 then (n * (3*n - 23) / 2) + (2*n - 31)
      else if n ≤ 55 then (n * (3*n - 23) / 2) + (4*n - 118)
      else (n * (3*n - 23) / 2) + (3*n - 69))

end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1

namespace Carbon

def tot : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => tot n f + f n

abbrev Table := Nat → Nat → Nat
def deg (n : Nat) (g : Table) (x : Nat) := tot n (fun y => if g x y = 1 then 1 else 0)
def total (n : Nat) (g : Table) := tot n (fun x => tot n (g x))
def bnd (n : Nat) : Nat :=
  if n ≤ 15 then 2*(n*n) - 6*n + 2 else
  if n = 16 then 422 else
  if n = 17 then 496 else 3*(n*n) - 23*n + 10

structure Input (n : Nat) (g : Table) : Prop where
  zero : ∀ x, x < n → ∀ y, y < n → (g x y = 0 ↔ x = y)
  symm : ∀ x, x < n → ∀ y, y < n → g x y = g y x
  two : ∀ x, x < n → ∀ y, y < n → g x y = 2 →
    ∃ z, z < n ∧ g x z = 1 ∧ g z y = 1
  cap : ∀ x, x < n → deg n g x ≤ 4
  clique : ∀ x, x < n → ∀ y, y < n → deg n g x < 4 → deg n g y < 4 → x ≠ y → g x y = 1
  deficit : (tot n (fun x => 4 - deg n g x) = 2 ∨ tot n (fun x => 4 - deg n g x) = 4)
  positive : ∀ x, x < n → 0 < deg n g x
  three : ∀ x, x < n → ∀ y, y < n → g x y = 3 → ∃ z, z < n ∧ g x z = 1 ∧ g z y = 2
  tri : ∀ x, x < n → ∀ y, y < n → ∀ z, z < n → g x y = 1 → g y z = 1 → g x z ≤ 2
  step : ∀ x, x < n → ∀ y, y < n → x ≠ y → ∃ z, z < n ∧ g x z = 1 ∧ g z y < g x y
end Carbon

-- Lower

namespace Carbon
namespace Low

theorem mono {n} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    tot n f ≤ tot n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tot,tot]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem teq {n} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    tot n f = tot n g := by
  exact Nat.le_antisymm (mono fun i hi => Nat.le_of_eq (h i hi)) (mono fun i hi => Nat.le_of_eq (h i hi).symm)

theorem tplus (n) (f g : Nat → Nat) :
    tot n (fun i => f i + g i) = tot n f + tot n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tot, ih]; omega

theorem tc (n c : Nat) : tot n (fun _ => c) = c*n := by
  induction n with
  | zero => simp [tot]
  | succ n ih => simp [tot,ih,Nat.mul_succ]

theorem tscale (n k) (f : Nat → Nat) :
    tot n (fun i => k * f i) = k * tot n f := by
  induction n with
  | zero => simp [tot]
  | succ n ih => simp only [tot, ih, Nat.mul_add]

def pt (i j : Nat) : Nat := if j = i then 1 else 0

theorem single {n i : Nat} (hi : i < n) (f : Nat → Nat) :
    tot n (fun j => pt i j * f j) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tot]
    by_cases e : i = n
    · subst i
      have hz : tot n (fun j => pt n j * f j) = tot n (fun _ => 0) := by
        apply teq
        intro j hj
        simp [pt, Nat.ne_of_lt hj]
      rw [hz,tc]
      simp [pt]
    · rw [ih (by omega)]
      simp [pt,Ne.symm e]

theorem point {n i} (hi : i < n) : tot n (pt i) = 1 := by
  simpa using single hi (fun _ => 1)

theorem term {n i} (hi : i < n) (f : Nat → Nat) :
    f i ≤ tot n f := by
  have h : tot n (fun j => pt i j * f j) ≤ tot n f := by
    apply mono
    intro j hj
    unfold pt
    split <;> simp
  rw [single hi] at h
  exact h

theorem flip (n m : Nat) (f : Table) :
    tot n (fun i => tot m (f i)) = tot m (fun j => tot n (fun i => f i j)) := by
  induction n with
  | zero => simp [tot,tc]
  | succ n ih =>
    simp only [tot,ih,tplus]

def adj (g : Table) (x y : Nat) : Nat := if g x y = 1 then 1 else 0
def far (g : Table) (x y : Nat) : Nat := if 3 ≤ g x y then 1 else 0
def miss (n : Nat) (g : Table) (x : Nat) := tot n (far g x)

variable {n : Nat} {g : Table}

/-- A vertex counts itself, its far vertices, and all length-one and
length-two walks, omitting the degree-many immediate returns. -/
theorem walks (h : Input n g) {x} (hx : x < n) :
    n ≤ 1 + miss n g x + tot n (fun y => adj g x y * deg n g y) := by
  let f : Table := fun z y => adj g x y * (pt y z + adj g y z)
  have hcount : tot n (fun z => 1 + deg n g x * pt x z) ≤
      tot n (fun z => 1 * pt x z + far g x z + tot n (f z)) := by
    apply mono
    intro z hz
    by_cases e : z = x
    · subst z
      have he : tot n (f x) = deg n g x := by
        unfold deg
        apply teq
        intro y hy
        simp only [f,adj,h.symm y hy x hx]
        by_cases e' : x = y
        · subst y
          simp [(h.zero x hx x hx).mpr rfl]
        · simp [pt, e']
      rw [he]
      simp [pt]
    · have nonzero : g x z ≠ 0 := fun he => e ((h.zero x hx z hz).mp he).symm
      have either : 3 ≤ g x z ∨ g x z = 1 ∨ g x z = 2 := by omega
      rcases either with h3|h1|h2
      · simp [pt,e,far,h3]
      · have t := term hz (f z)
        have ff : 1 ≤ f z z := by simp [f,pt,adj,h1]
        simp only [pt, if_neg e, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
        omega
      · obtain ⟨y,hy,ha,hb⟩ := h.two x hx z hz h2
        have t := term hy (f z)
        have ff : 1 ≤ f z y := by simp [f,adj,ha,hb]
        simp only [pt, if_neg e, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
        omega
  have he : tot n (fun z => tot n (f z)) =
      deg n g x + tot n (fun y => adj g x y * deg n g y) := by
    rw [flip]
    change _ = tot n (adj g x) + _
    rw [← tplus]
    apply teq
    intro y hy
    change tot n (fun z => adj g x y * (pt y z + adj g y z)) = _
    rw [tscale,tplus,point hy,Nat.mul_add,Nat.mul_one]
    rfl
  rw [tplus,tc,tscale,point hx,tplus,he,tplus,tscale,point hx] at hcount
  unfold miss
  omega

theorem deficientPair (h : Input n g) :
    ∃ u, u < n ∧ ∃ v, v < n ∧ g u v = 1 ∧ deg n g u + deg n g v ≤ 6 := by
  have hd := h.deficit
  have hs : ∃ u, u < n ∧ deg n g u < 4 := by
    apply Classical.byContradiction; intro nh
    have hz : tot n (fun x => 4 - deg n g x) = tot n (fun _ => 0) := by
      apply teq
      intro x hx
      have : ¬deg n g x < 4 := fun hl => nh ⟨x,hx,hl⟩
      omega
    rw [tc] at hz
    omega
  obtain ⟨u,hu,hdu⟩ := hs
  refine ⟨u,hu,?_⟩
  by_cases hsmall : deg n g u ≤ 2
  · have hp := h.positive u hu
    have hn : ∃ v, v < n ∧ g u v = 1 := by
      apply Classical.byContradiction; intro nh
      have hz : deg n g u = tot n (fun _ => 0) := by
        unfold deg
        apply teq
        intro x hx
        exact if_neg (fun he => nh ⟨x,hx,he⟩)
      rw [tc] at hz
      omega
    obtain ⟨v,hv,ha⟩ := hn
    exact ⟨v,hv,ha,Nat.add_le_add hsmall (h.cap v hv)⟩
  · have hs' : ∃ v, v < n ∧ deg n g v < 4 ∧ u ≠ v := by
      apply Classical.byContradiction; intro nh
      have hz : tot n (fun x => 4 - deg n g x) = tot n (pt u) := by
        apply teq
        intro x hx
        by_cases e : u = x
        · subst x
          simp [pt]
          omega
        · have : ¬deg n g x < 4 := fun hl => nh ⟨x,hx,hl,e⟩
          simp only [pt, if_neg (Ne.symm e)]
          omega
      rw [point hu] at hz
      omega
    obtain ⟨v,hv,hdv,ne⟩ := hs'
    exact ⟨v,hv,h.clique u hu v hv hdu hdv ne, by omega⟩

theorem nearBound (h : Input n g) {x} (hx : x < n) :
    n ≤ 17 + miss n g x := by
  have hsum : tot n (fun y => adj g x y * deg n g y) ≤
      tot n (fun y => 4 * adj g x y) := by
    apply mono
    intro y hy
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (h.cap y hy)
  rw [tscale] at hsum
  change _ ≤ 4 * deg n g x at hsum
  have := walks h hx
  have := h.cap x hx
  omega

theorem nearPair (h : Input n g) {u v} (hu : u < n) (hv : v < n)
    (ha : g u v = 1) :
    n + 4 ≤ 1 + miss n g u + 4 * deg n g u + deg n g v := by
  have hsum : tot n (fun y => adj g u y * deg n g y + 4 * pt v y) ≤
      tot n (fun y => 4 * adj g u y + deg n g v * pt v y) := by
    apply mono
    intro y hy
    by_cases e : y = v
    · subst y
      simp [pt,adj,ha,Nat.add_comm]
    · simp only [pt,if_neg e,Nat.mul_zero,Nat.add_zero]
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (h.cap y hy)
  rw [tplus,tscale,point hv,tplus,tscale,tscale,point hv] at hsum
  have := walks h hu
  change _ ≤ 4 * deg n g u + _ at hsum
  omega

def marks (u v x : Nat) := pt u x + pt v x

theorem marksum {u v} (hu : u < n) (hv : v < n) (f : Nat → Nat) :
    tot n (fun x => marks u v x * f x) = f u + f v := by
  simp only [marks,Nat.add_mul,tplus,single hu,single hv]

theorem noTie (h : Input n g) {u v} (hu : u < n) (hv : v < n)
    (ha : g u v = 1) : u ≠ v := by
  intro e
  have := (h.zero u hu v hv).mpr e
  omega

theorem tags {u v x} (hne : u ≠ v) :
    marks u v x = 0 ∨ (marks u v x = 1 ∧ (x = u ∨ x = v)) := by
  unfold marks pt
  split <;> split <;> omega

/-- The far pairs incident to either end of an edge are all distinct.
Count both orientations of these pairs. -/
theorem doubleCount (h : Input n g) {u v} (hu : u < n) (hv : v < n)
    (ha : g u v = 1) :
    2 * (miss n g u + miss n g v) ≤ tot n (miss n g) := by
  let f : Table := fun x y => marks u v x * far g x y
  have ht : tot n (fun x => tot n (f x)) = miss n g u + miss n g v := by
    unfold f
    simp only [tscale]
    exact marksum hu hv (miss n g)
  have hr : tot n (fun x => tot n (fun y => f y x)) = miss n g u + miss n g v := by
    rw [← flip n n f]
    exact ht
  have hn := noTie h hu hv ha
  rw [Nat.two_mul,← ht]
  have hs : tot n (fun x => tot n (f x)) + tot n (fun x => tot n (fun y => f y x)) ≤
      tot n (miss n g) := by
    rw [← tplus]
    apply mono
    intro x hx
    rw [← tplus]
    unfold miss
    apply mono
    intro y hy
    have z : g x x = 0 := (h.zero x hx x hx).mpr rfl
    have hab : g v u = 1 := (h.symm v hv u hu).trans ha
    unfold f far
    rw [h.symm y hy x hx]
    rcases tags (x:=x) hn with tx|⟨tx,ex⟩ <;>
      rcases tags (x:=y) hn with ty|⟨ty,ey⟩ <;>
      simp only [tx,ty,Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_zero,Nat.le_refl] <;> try omega
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;>
      split <;> omega
  omega

theorem allCount (h : Input n g) {u v} (hu : u < n) (hv : v < n)
    (ha : g u v = 1) :
    n*n + (17 + miss n g u) + (17 + miss n g v) ≤
      17*n + tot n (miss n g) + (n + n) := by
  have hn := noTie h hu hv ha
  have hs : tot n (fun x => n + marks u v x * (17 + miss n g x)) ≤
      tot n (fun x => 17 + miss n g x + marks u v x * n) := by
    apply mono
    intro x hx
    have := nearBound h hx
    rcases tags (x:=x) hn with tx|⟨tx,_⟩ <;>
      simp only [tx,Nat.zero_mul,Nat.one_mul,Nat.add_zero] <;> omega
  rw [tplus,tc,marksum hu hv,tplus,marksum hu hv,tplus,tc] at hs
  omega

theorem missBound (h : Input n g) :
    (4*n ≤ tot n (miss n g) + 48) ∧
      (n*n + 10 ≤ 17*n + tot n (miss n g)) := by
  obtain ⟨u,hu,v,hv,ha,ds⟩ := deficientPair h
  have hu' := nearPair h hu hv ha
  have hv' := nearPair h hv hu ((h.symm v hv u hu).trans ha)
  have hf := doubleCount h hu hv ha
  have ha' := allCount h hu hv ha
  omega

def beyond (g : Table) (x y : Nat) : Nat := if 4 ≤ g x y then 1 else 0

theorem counting (h : Input n g) :
    2*(n*n) + tot n (fun x => 4 - deg n g x) + tot n (miss n g) + tot n (fun x => tot n (beyond g x)) ≤
      total n g + 6*n := by
  have hrow : ∀ x, x < n →
      2*n + miss n g x + tot n (beyond g x) ≤
        tot n (g x) + deg n g x + 2 := by
    intro x hx
    have hc : tot n (fun y => 2 + far g x y + beyond g x y) ≤
        tot n (fun y => g x y + adj g x y + 2 * pt x y) := by
      apply mono
      intro y hy
      have := h.zero x hx y hy
      unfold far beyond adj pt
      split <;> split <;> split <;> split <;> omega
    rw [tplus,tplus,tc,tplus,tplus,tscale,point hx,Nat.mul_one] at hc
    exact hc
  have hs := mono hrow
  rw [tplus,tplus,tc,tplus,tplus,tc,Nat.mul_assoc] at hs
  have hd : tot n (deg n g) + tot n (fun x => 4 - deg n g x) = 4*n := by
    rw [← tplus, ← tc n 4]
    apply teq
    intro x hx
    exact Nat.add_sub_of_le (h.cap x hx)
  have hf := h.deficit
  unfold total
  omega

/-- Summed radius-two walk counts are the sum of squared degrees.
A deficit of two forces every degree to be at least two, so its cost
in this sum is at least six per unit. A deficit of four already costs
at least five per unit as every degree is positive. -/
theorem radiusTwo (h : Input n g) :
    n*n + 4*tot n (fun x => 4 - deg n g x) + 4 ≤ 17*n + tot n (miss n g) := by
  let cost := fun x => deg n g x * deg n g x
  let deficit := fun x => 4 - deg n g x
  have hd : tot n deficit = 2 ∨ tot n deficit = 4 := h.deficit
  have hs : tot n cost + 4*tot n deficit + 4 ≤ 16*n := by
    rcases hd with h2|h4
    · have hq : tot n (fun x => cost x + 6 * deficit x) ≤ tot n (fun _ => 16) := by
        apply mono
        intro x hx
        have hp := term hx deficit
        rw [h2] at hp
        have hu := h.cap x hx
        unfold cost deficit at *
        have : deg n g x = 2 ∨ deg n g x = 3 ∨ deg n g x = 4 := by omega
        rcases this with e|e|e <;> rw [e]
        decide
      rw [tplus,tscale,h2,tc] at hq
      omega
    · have hq : tot n (fun x => cost x + 5 * deficit x) ≤ tot n (fun _ => 16) := by
        apply mono
        intro x hx
        have hl := h.positive x hx
        have hu := h.cap x hx
        unfold cost deficit
        have : deg n g x = 1 ∨ deg n g x = 2 ∨ deg n g x = 3 ∨ deg n g x = 4 := by omega
        rcases this with e|e|e|e <;> rw [e] <;> decide
      rw [tplus,tscale,h4,tc] at hq
      omega
  have hx : tot n (fun x => n) ≤
      tot n (fun x => 1 + miss n g x + tot n (fun y => adj g x y * deg n g y)) :=
    mono (fun x hx => walks h hx)
  have he : tot n (fun x => tot n (fun y => adj g x y * deg n g y)) = tot n cost := by
    rw [flip n n (fun x y => adj g x y * deg n g y)]
    apply teq
    intro y hy
    change _ = deg n g y * tot n (adj g y)
    rw [← tscale]
    apply teq
    intro x hx'
    unfold adj
    rw [h.symm x hx' y hy,Nat.mul_comm]
  rw [tc,tplus,he,tplus,tc] at hx
  unfold deficit at hs
  omega

end Low

open Low in
theorem lowerSharp {n : Nat} {g : Table} (hn : 18 ≤ n) (h : Input n g) :
    bnd n + 4 + 5*(tot n (fun x => 4 - deg n g x) - 2) + tot n (fun x => tot n (fun y => if 4 ≤ g x y then 1 else 0)) ≤ total n g := by
  have hc := counting h
  unfold beyond at hc
  have hf := radiusTwo h
  have := h.deficit
  have hmul : 18*n ≤ n*n := Nat.mul_le_mul_right n hn
  unfold bnd
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  omega

theorem lowerPlus {n : Nat} {g : Table} (hn : 18 ≤ n) (h : Input n g) :
    bnd n + 4 + tot n (fun x => tot n (fun y => if 4 ≤ g x y then 1 else 0)) ≤ total n g := by
  have := lowerSharp hn h
  omega

open Low in
theorem lower {n : Nat} {g : Table} (hn : 5 ≤ n) (h : Input n g) :
    bnd n ≤ total n g := by
  by_cases hl : 18 ≤ n
  · have := lowerPlus hl h
    omega
  have hc := counting h
  have hf := (missBound h).1
  have := h.deficit
  have hmul : 5*n ≤ n*n := Nat.mul_le_mul_right n hn
  unfold bnd
  split
  · omega
  split
  · rename_i e
    subst n
    omega
  · have e : n = 17 := by omega
    subst n
    rw [if_pos rfl]
    omega

end Carbon

-- Third

namespace Carbon.Third
open Carbon.Low

variable {n : Nat} {g : Table}

def atTwo (g : Table) (x z : Nat) := if g x z = 2 then 1 else 0
def atThree (g : Table) (x y : Nat) := if g x y = 3 then 1 else 0
def far4 (g : Table) (x y : Nat) := if 4 ≤ g x y then 1 else 0
def miss4 (n : Nat) (g : Table) (x : Nat) := tot n (far4 g x)

/-- Every vertex at distance two has a predecessor, leaving at most
three incident edges that can lead to the next shell. -/
theorem children (h : Input n g) {x z} (hx : x < n) (hz : z < n)
    (h2 : g x z = 2) :
    tot n (fun y => adj g z y * atThree g x y) ≤ 3 := by
  obtain ⟨w,hw,e,f⟩ := h.two x hx z hz h2
  have hs : tot n (fun y => adj g z y * atThree g x y + pt w y) ≤ deg n g z := by
    change _ ≤ tot n (adj g z)
    apply mono
    intro y hy
    by_cases E : y = w
    · subst y
      simp [adj,pt,atThree,e,h.symm z hz w hw,f]
    · simp only [pt,if_neg E,Nat.add_zero]
      unfold atThree
      split <;> simp
  rw [tplus,point hw] at hs
  have := h.cap z hz
  omega

theorem thirdCount (h : Input n g) {x} (hx : x < n) :
    tot n (atThree g x) ≤ 3 * tot n (atTwo g x) := by
  let f : Table := fun z y => atTwo g x z * (adj g z y * atThree g x y)
  have hs : tot n (atThree g x) ≤ tot n (fun y => tot n (fun z => f z y)) := by
    apply mono
    intro y hy
    by_cases E : g x y = 3
    · obtain ⟨z,hz,e,d⟩ := h.three y hy x hx ((h.symm y hy x hx).trans E)
      apply Nat.le_trans _ (term hz (fun z => f z y))
      simp [f,atTwo,atThree,adj,E,h.symm z hz y hy,h.symm x hx z hz,e,d]
    · simp [atThree,E]
  rw [← flip n n f] at hs
  apply Nat.le_trans hs
  rw [← tscale]
  apply mono
  intro z hz
  change tot n (fun y => atTwo g x z * (adj g z y * atThree g x y)) ≤ _
  rw [tscale]
  by_cases E : g x z = 2
  · simpa [atTwo,E] using children h hx hz E
  · simp [atTwo,E]

theorem shells (h : Input n g) {u} (hu : u < n) :
    n = 1 + deg n g u + tot n (atTwo g u) + miss n g u ∧
    miss n g u ≤ 3 * tot n (atTwo g u) + miss4 n g u := by
  have hpart : tot n (fun y => pt u y + adj g u y + atTwo g u y + far g u y) =
      tot n (fun _ => 1) := by
    apply teq
    intro y hy
    have H := h.zero u hu y hy
    unfold pt adj atTwo far
    split <;> split <;> split <;> split <;> omega
  rw [tplus,tplus,tplus,point hu,tc] at hpart
  change 1 + deg n g u + tot n (atTwo g u) + miss n g u = 1*n at hpart
  have hsplit : miss n g u = tot n (atThree g u) + miss4 n g u := by
    unfold miss miss4
    rw [← tplus]
    apply teq
    intro y hy
    unfold far atThree far4
    split <;> split <;> split <;> omega
  have hth := thirdCount h hu
  omega

/-- Bound the ball of radius three about u using the degree of u
and of one of its neighbors v. -/
theorem ball (h : Input n g) {u v} (hu : u < n) (hv : v < n)
    (ha : g u v = 1) :
    n + 15 ≤ miss4 n g u + 13 * deg n g u + 4 * deg n g v := by
  have hs := shells h hu
  have hnear := nearPair h hu hv ha
  omega

theorem doubleCount4 (h : Input n g) {u v} (hu : u < n) (hv : v < n)
    (ha : g u v = 1) :
    2 * (miss4 n g u + miss4 n g v) ≤ tot n (miss4 n g) := by
  let f : Table := fun x y => marks u v x * far4 g x y
  have ht : tot n (fun x => tot n (f x)) = miss4 n g u + miss4 n g v := by
    unfold f
    simp only [tscale]
    exact marksum hu hv (miss4 n g)
  have hr : tot n (fun x => tot n (fun y => f y x)) = miss4 n g u + miss4 n g v := by
    rw [← flip n n f]
    exact ht
  have hn := noTie h hu hv ha
  rw [Nat.two_mul,← ht]
  have hs : tot n (fun x => tot n (f x)) + tot n (fun x => tot n (fun y => f y x)) ≤
      tot n (miss4 n g) := by
    rw [← tplus]
    apply mono
    intro x hx
    rw [← tplus]
    unfold miss4
    apply mono
    intro y hy
    have z : g x x = 0 := (h.zero x hx x hx).mpr rfl
    have hab : g v u = 1 := (h.symm v hv u hu).trans ha
    unfold f far4
    rw [h.symm y hy x hx]
    rcases tags (x:=x) hn with tx|⟨tx,ex⟩ <;>
      rcases tags (x:=y) hn with ty|⟨ty,ey⟩ <;>
      simp only [tx,ty,Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_zero,Nat.le_refl] <;> try omega
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;>
      split <;> omega
  omega

theorem lower (h : Input n g) (u v : Nat) (hu : u < n) (hv : v < n)
    (ha : g u v = 1) (hd : deg n g u + deg n g v ≤ 6) :
    4*n ≤ 144 + tot n (fun x => tot n (fun y => if 4 ≤ g x y then 1 else 0)) := by
  have hx := ball h hu hv ha
  have hy := ball h hv hu ((h.symm v hv u hu).trans ha)
  have hsum := doubleCount4 h hu hv ha
  change 4*n ≤ 144 + tot n (miss4 n g)
  omega


def lowMark (n : Nat) (g : Table) (x : Nat) :=
  if deg n g x < 4 then 1 else 0

/-- At a deficient vertex x, the other deficits are all in the first shell.
Thus when the total deficit is four, the third ball misses at least
n - 37 + 9 (4 - degree x) vertices for n ≥ 37. -/
theorem atDef (h : Input n g) (hn : 37 ≤ n)
    (hd : tot n (fun x => 4 - deg n g x) = 4) (x : Nat) (hx : x < n) :
    (n-37) * lowMark n g x + 9 * (4-deg n g x) ≤
      lowMark n g x * miss4 n g x := by
  by_cases fx : deg n g x < 4
  · have ht : tot n (fun y => adj g x y * deg n g y + (4 - deg n g y)) ≤
        tot n (fun y => 4 * adj g x y + (4 - deg n g x) * pt x y) := by
      apply mono
      intro y hy
      by_cases e : x = y
      · subst y
        simp [adj,pt,(h.zero x hx x hx).mpr rfl]
      · have hcap := h.cap y hy
        by_cases fy : deg n g y < 4
        · simp [adj,h.clique x hx y hy fx fy e,pt,Ne.symm e]
          omega
        · simp [adj,pt,Ne.symm e,show deg n g y = 4 by omega]
    rw [tplus,hd,tplus,tscale,tscale,point hx] at ht
    change _ + 4 ≤ 4 * deg n g x + (4 - deg n g x) * 1 at ht
    have hw := walks h hx
    have hs := shells h hx
    simp only [lowMark,if_pos fx,Nat.one_mul,Nat.mul_one]
    omega
  · simp [lowMark,fx,show 4 - deg n g x = 0 by omega]

/-- When the total deficit is four, at least two vertices are deficient.
Their far pairs can be counted twice since no two of them are far apart. -/
theorem lowerH2 (h : Input n g) (hn : 37 ≤ n)
    (hd : tot n (fun x => 4 - deg n g x) = 4) :
    4*n ≤ 76 + tot n (fun x => tot n (fun y => if 4 ≤ g x y then 1 else 0)) := by
  have hk : tot n (fun x => 4 - deg n g x) ≤ tot n (fun x => 3 * lowMark n g x) := by
    apply mono
    intro x hx
    have := h.positive x hx
    unfold lowMark
    split <;> omega
  rw [hd,tscale] at hk
  have hk' := Nat.mul_le_mul_left (n-37) (show 2 ≤ tot n (lowMark n g) by omega)
  have hr := mono (atDef h hn hd)
  rw [tplus,tscale,tscale,hd] at hr
  let f : Table := fun x y => lowMark n g x * far4 g x y
  have ht : tot n (fun x => tot n (f x)) =
      tot n (fun x => lowMark n g x * miss4 n g x) := by
    simp only [f,miss4,tscale]
  have hs : tot n (fun x => tot n (f x)) + tot n (fun x => tot n (fun y => f y x)) ≤
      tot n (miss4 n g) := by
    rw [← tplus]
    apply mono
    intro x hx
    rw [← tplus]
    unfold miss4
    apply mono
    intro y hy
    unfold f far4 lowMark
    rw [h.symm y hy x hx]
    by_cases d : 4 ≤ g x y
    · have e : x ≠ y := fun he => by have := (h.zero x hx y hy).mpr he; omega
      have := h.clique x hx y hy
      simp only [if_pos d,Nat.mul_one]
      split <;> split <;> omega
    · simp [d]
  rw [← flip n n f,ht] at hs
  change 4*n ≤ 76 + tot n (miss4 n g)
  omega

end Carbon.Third

-- Plus

namespace Carbon.Plus
open Carbon.Low Carbon.Third Classical
variable {n : Nat} {g : Table}

private def gap (n : Nat) (g : Table) (x : Nat) := 4 - deg n g x
private def rim (n : Nat) (g : Table) (x : Nat) :=
  tot n (fun y => adj g x y * gap n g y)
private def nextRim (n : Nat) (g : Table) (x : Nat) :=
  tot n (fun y => atTwo g x y * gap n g y)
private def Vic (n : Nat) (g : Table) (x : Nat) :=
  ∃ y, y < n ∧ deg n g y < 4 ∧ g x y ≤ 1
private noncomputable def mark (n : Nat) (g : Table) (x : Nat) := if Vic n g x then 1 else 0

private theorem nearby (h : Input n g) {x y} (hx : x < n) (hy : y < n)
    (hv : Vic n g x) (hdy : deg n g y < 4) : g x y ≤ 2 := by
  obtain ⟨z,hz,hz',e⟩ := hv
  by_cases ex : x = z
  · subst z
    by_cases ey : x = y
    · have := (h.zero x hx y hy).mpr ey
      omega
    · exact Nat.le_trans (Nat.le_of_eq (h.clique x hx y hy hz' hdy ey)) (by decide)
  · by_cases ey : z = y
    · subst z; omega
    have : g x z ≠ 0 := fun hzero => ex ((h.zero x hx z hz).mp hzero)
    exact h.tri x hx z hz y hy (by omega) (h.clique z hz y hy hz' hdy ey)

/-- The third shell loses one possible child for every unfilled bond in the second shell. -/
private theorem tighter (h : Input n g) {x} (hx : x < n) :
    tot n (atThree g x) + nextRim n g x ≤ 3 * tot n (atTwo g x) := by
  let f : Table := fun z y => atTwo g x z * (adj g z y * atThree g x y)
  have hs : tot n (atThree g x) ≤ tot n (fun y => tot n (fun z => f z y)) := by
    apply mono
    intro y hy
    by_cases E : g x y = 3
    · obtain ⟨z,hz,e,d⟩ := h.three y hy x hx ((h.symm y hy x hx).trans E)
      apply Nat.le_trans _ (term hz (fun z => f z y))
      simp [f,atTwo,atThree,adj,E,h.symm z hz y hy,h.symm x hx z hz,e,d]
    · simp [atThree,E]
  rw [← flip n n f] at hs
  apply Nat.le_trans (Nat.add_le_add_right hs _)
  unfold nextRim
  rw [← tplus,← tscale]
  apply mono
  intro z hz
  change tot n (fun y => atTwo g x z * (adj g z y * atThree g x y)) + _ ≤ _
  rw [tscale]
  by_cases E : g x z = 2
  · obtain ⟨w,hw,e,f⟩ := h.two x hx z hz E
    have hb : tot n (fun y => adj g z y * atThree g x y + pt w y) ≤ deg n g z := by
      change _ ≤ tot n (adj g z)
      apply mono
      intro y hy
      by_cases ey : y = w
      · subst y
        simp [adj,pt,atThree,e,h.symm z hz w hw,f]
      · simp only [pt,if_neg ey,Nat.add_zero]
        unfold atThree
        split <;> simp
    rw [tplus,point hw] at hb
    have := h.cap z hz
    simp only [atTwo,if_pos E,Nat.one_mul,Nat.mul_one,gap]
    omega
  · simp [atTwo,E]

private theorem bound (h : Input n g) (hn : 49 ≤ n)
    (hd : tot n (gap n g) = 4) (x : Nat) (hx : x < n) :
    (n-49) * mark n g x + 12 * gap n g x + 3 * rim n g x ≤
      mark n g x * miss4 n g x := by
  by_cases hv : Vic n g x
  · have hh : tot n (fun y => pt x y * gap n g y + adj g x y * gap n g y +
        atTwo g x y * gap n g y) = tot n (gap n g) := by
      apply teq
      intro y hy
      by_cases dy : deg n g y < 4
      · have := nearby h hx hy hv dy
        have := h.zero x hx y hy
        unfold pt adj atTwo
        split <;> split <;> split <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega
      · simp [gap,show 4 - deg n g y = 0 by omega]
    rw [tplus,tplus,single hx,hd] at hh
    change gap n g x + rim n g x + nextRim n g x = 4 at hh
    have ht : tot n (fun y => adj g x y * deg n g y) + rim n g x = 4 * deg n g x := by
      unfold rim
      change _ = 4 * tot n (adj g x)
      rw [← tplus,← tscale]
      apply teq
      intro y hy
      unfold gap
      rw [← Nat.mul_add,Nat.add_sub_of_le (h.cap y hy),Nat.mul_comm]
    have hw := walks h hx
    have hp : miss n g x = tot n (atThree g x) + miss4 n g x := by
      unfold miss miss4
      rw [← tplus]
      apply teq
      intro y hy
      unfold far atThree far4
      split <;> split <;> split <;> omega
    have hh' := (shells h hx).1
    have hu := tighter h hx
    have hg : gap n g x + deg n g x = 4 := Nat.sub_add_cancel (h.cap x hx)
    simp only [mark,if_pos hv,Nat.mul_one,Nat.one_mul]
    omega
  · have ht : rim n g x = tot n (fun _ => 0) := by
      apply teq
      intro y hy
      by_cases dy : deg n g y < 4
      · have : g x y ≠ 1 := fun e => hv ⟨y,hy,dy,Nat.le_of_eq e⟩
        simp [adj,this]
      · simp [gap,show 4 - deg n g y = 0 by omega]
    have hd' : ¬deg n g x < 4 :=
      fun e => hv ⟨x,hx,e,by rw [(h.zero x hx x hx).mpr rfl]; decide⟩
    simp [mark,hv,ht,tc,gap,show 4 - deg n g x = 0 by omega]

private theorem markedDegree (h : Input n g) {x} (hx : x < n) (hd : deg n g x < 4) :
    1 + deg n g x ≤ tot n (mark n g) := by
  have hs : tot n (fun y => pt x y + adj g x y) ≤ tot n (mark n g) := by
    apply mono
    intro y hy
    have hz := h.zero x hx y hy
    by_cases e : g x y ≤ 1
    · have hv : Vic n g y := ⟨x,hx,hd,by rw [h.symm y hy x hx]; exact e⟩
      simp only [pt,adj,mark,if_pos hv]
      split <;> split <;> omega
    · simp only [pt,adj]
      split <;> split <;> omega
  rw [tplus,point hx] at hs
  exact hs

private theorem double (h : Input n g)
    (tri3 : ∀ x, x < n → ∀ y, y < n → ∀ z, z < n →
      g x y = 1 → g y z ≤ 2 → g x z ≤ 3) :
    2 * tot n (fun x => mark n g x * miss4 n g x) ≤ tot n (miss4 n g) := by
  let f : Table := fun x y => mark n g x * far4 g x y
  have ht : tot n (fun x => tot n (f x)) =
      tot n (fun x => mark n g x * miss4 n g x) := by
    simp only [f,miss4,tscale]
  have hs : tot n (fun x => tot n (f x)) + tot n (fun x => tot n (fun y => f y x)) ≤
      tot n (miss4 n g) := by
    rw [← tplus]
    apply mono
    intro x hx
    rw [← tplus]
    unfold miss4
    apply mono
    intro y hy
    unfold f far4 mark
    rw [h.symm y hy x hx]
    by_cases d : 4 ≤ g x y
    · have nxy : Vic n g x → ¬ Vic n g y := by
        intro hv hw
        obtain ⟨z,hz,zd,e⟩ := hv
        have t := nearby h hy hz hw zd
        rw [h.symm y hy z hz] at t
        by_cases eq : x = z
        · subst z; omega
        have ne : g x z ≠ 0 := fun e' => eq ((h.zero x hx z hz).mp e')
        have := tri3 x hx z hz y hy (by omega) t
        omega
      simp only [if_pos d,Nat.mul_one]
      split <;> split <;> first | omega | exact False.elim (nxy (by assumption) (by assumption))
    · simp [d]
  rw [← flip n n f,ht] at hs
  omega

theorem strongH2 (h : Input n g) (hn : 49 ≤ n)
    (hd : tot n (fun x => 4 - deg n g x) = 4)
    (tri3 : ∀ x, x < n → ∀ y, y < n → ∀ z, z < n →
      g x y = 1 → g y z ≤ 2 → g x z ≤ 3) :
    6*n ≤ 162 + tot n (fun x => tot n (fun y => if 4 ≤ g x y then 1 else 0)) ∧
    (n ≤ 55 → 8*n ≤ 260 + tot n (fun x => tot n (fun y => if 4 ≤ g x y then 1 else 0))) := by
  change tot n (gap n g) = 4 at hd
  have hk : tot n (gap n g) ≤ tot n (fun x => 3 * lowMark n g x) := by
    apply mono
    intro x hx
    have := h.positive x hx
    unfold lowMark gap
    split <;> omega
  rw [hd,tscale] at hk
  have hm : 3 ≤ tot n (mark n g) := by
    apply Classical.byContradiction
    intro hm
    have hs : tot n (fun x => 3 * lowMark n g x) ≤ tot n (gap n g) := by
      apply mono
      intro x hx
      have := h.positive x hx
      unfold lowMark gap
      split
      · have := markedDegree h hx (by assumption)
        omega
      · omega
    rw [tscale,hd] at hs
    omega
  have hb : tot n (rim n g) = tot n (fun x => deg n g x * gap n g x) := by
    unfold rim
    rw [Low.flip]
    apply teq
    intro x hx
    rw [Nat.mul_comm,deg,← tscale]
    apply teq
    intro y hy
    rw [Nat.mul_comm]
    simp only [adj,h.symm y hy x hx]
  have hc : tot n (fun x => 3 * lowMark n g x) ≤ tot n (rim n g) := by
    rw [hb]
    apply mono
    intro x hx
    have := h.positive x hx
    have := h.cap x hx
    unfold lowMark gap
    rcases (show deg n g x = 1 ∨ deg n g x = 2 ∨ deg n g x = 3 ∨ deg n g x = 4 by omega)
      with e|e|e|e <;> simp [e]
  rw [tscale] at hc
  have ht := mono (bound h hn hd)
  rw [tplus,tplus,tscale,tscale,tscale,hd] at ht
  have hp := double h tri3
  have hm' := Nat.mul_le_mul_left (n-49) hm
  change 6*n ≤ 162 + tot n (miss4 n g) ∧ (n ≤ 55 → 8*n ≤ 260 + tot n (miss4 n g))
  by_cases k : 4 ≤ tot n (mark n g)
  · have := Nat.mul_le_mul_left (n-49) k
    constructor
    · omega
    · intro h55; omega
  · have hs : tot n (fun x => 6 * lowMark n g x) ≤
        tot n (fun x => deg n g x * gap n g x + gap n g x) := by
      apply mono
      intro x hx
      have := h.positive x hx
      by_cases e : deg n g x < 4
      · have := markedDegree h hx e
        rcases (show deg n g x = 1 ∨ deg n g x = 2 by omega) with d|d <;>
          simp [d,lowMark,gap]
      · simp [lowMark,e]
    rw [tscale,tplus,hd,← hb] at hs
    constructor
    · omega
    · intro h55; omega

theorem lowerH2 (h : Input n g) (hn : 49 ≤ n)
    (hd : tot n (fun x => 4 - deg n g x) = 4)
    (tri3 : ∀ x, x < n → ∀ y, y < n → ∀ z, z < n →
      g x y = 1 → g y z ≤ 2 → g x z ≤ 3) :
    6*n ≤ 162 + tot n (fun x => tot n (fun y => if 4 ≤ g x y then 1 else 0)) := by
  have := (strongH2 h hn hd tri3).1
  omega

end Carbon.Plus

namespace Carbon
open scoped BigOperators

theorem sumFin {n : ℕ} (f : Nat → Nat) : (∑ i : Fin n, f i.val) = tot n f := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [Finset.sum_range_succ, ih, tot]

end Carbon


namespace LowerBridge
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open Carbon Low
open scoped BigOperators
open Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Every nontrivial shortest walk has a first edge decreasing the distance by one. -/
theorem firstEdge (hc : G.Connected) {x y : Fin n} (h : x ≠ y) :
    ∃ z, G.dist x z = 1 ∧ G.dist z y + 1 = G.dist x y := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact False.elim (h rfl)
  | @cons _ b _ e p =>
    have he := SimpleGraph.dist_eq_one_iff_adj.mpr e
    have le := SimpleGraph.dist_le p
    have tr := hc.dist_triangle (u := x) (v := b) (w := y)
    rw [SimpleGraph.Walk.length_cons] at hp
    exact ⟨b,he,by omega⟩

theorem transfer (hn : 5 ≤ n) (hc : OMA.S_chemical_graph_minimum_wiener_index_four_regular.Chemical G)
    (cl : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v)
    {k : ℕ} (hk : k = 2 ∨ k = 4) (sum : (∑ i, (4 - G.degree i)) = k) :
    ∃ t : Table, Input n t ∧ tot n (fun i => 4 - deg n t i) = k ∧
      (∀ x, x < n → ∀ y, y < n → ∀ z, z < n → t x z ≤ t x y + t y z) ∧
      total n t / 2 = OMA.S_chemical_graph_minimum_wiener_index_four_regular.wiener G := by
  obtain ⟨conn,cap⟩ := hc
  let v : ℕ → Fin n := fun i => if hi : i < n then ⟨i,hi⟩ else ⟨0,by omega⟩
  have val : ∀ i : Fin n, v i.val = i := by
    intro i
    simp [v,i.isLt]
  have iv : ∀ i, i < n → (v i).val = i := by
    intro i hi
    simp [v,hi]
  let t : Table := fun x y => G.dist (v x) (v y)
  have de : ∀ i, deg n t i = G.degree (v i) := by
    intro i
    unfold deg
    rw [← Carbon.sumFin, ← SimpleGraph.card_neighborFinset_eq_degree]
    have feq : G.neighborFinset (v i) =
        Finset.univ.filter (fun j : Fin n => t i j.val = 1) := by
      ext j
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
        true_and, t, val, SimpleGraph.dist_eq_one_iff_adj]
    rw [feq,Finset.card_filter]
  have ds : tot n (fun i => 4 - deg n t i) = k := by
    rw [← Carbon.sumFin]
    refine Eq.trans (Finset.sum_congr rfl ?_) sum
    intro i _
    rw [de, val]
  have tri : ∀ x, x < n → ∀ y, y < n → ∀ z, z < n → t x z ≤ t x y + t y z :=
    fun _ _ _ _ _ _ => conn.dist_triangle
  have zero : ∀ x, x < n → ∀ y, y < n → (t x y = 0 ↔ x = y) := by
    intro x hx y hy
    change G.dist (v x) (v y) = 0 ↔ x = y
    rw [conn.dist_eq_zero_iff, Fin.ext_iff, iv x hx, iv y hy]
  have step : ∀ x, x < n → ∀ y, y < n → x ≠ y →
      ∃ z, z < n ∧ t x z = 1 ∧ t z y + 1 = t x y := by
    intro x hx y hy ne
    have hne : v x ≠ v y := by rw [Ne,Fin.ext_iff,iv x hx,iv y hy]; exact ne
    obtain ⟨z,he,hl⟩ := firstEdge conn hne
    exact ⟨z.val,z.isLt,by simpa only [t,val] using he,by simpa only [t,val] using hl⟩
  refine ⟨t,?_,ds,tri,?_⟩
  · refine ⟨zero,fun _ _ _ _ => SimpleGraph.dist_comm,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro x hx y hy h
      have := zero x hx y hy
      obtain ⟨z,hz,e,l⟩ := step x hx y hy (by omega)
      exact ⟨z,hz,e,by omega⟩
    · intro x _
      rw [de]
      exact cap _
    · intro x hx y hy dx dy ne
      rw [de] at dx dy
      apply SimpleGraph.dist_eq_one_iff_adj.mpr
      apply cl _ _ dx dy
      rw [Ne,Fin.ext_iff,iv x hx,iv y hy]
      exact ne
    · rw [ds]
      exact hk
    · intro x hx
      let y := if x = 0 then 1 else 0
      have hy : y < n := by unfold y; split <;> omega
      obtain ⟨z,hz,e,_⟩ := step x hx y hy (by unfold y; split <;> omega)
      have hp := term hz (fun j => if t x j = 1 then 1 else 0)
      rw [if_pos e] at hp
      exact hp
    · intro x hx y hy h
      have := zero x hx y hy
      obtain ⟨z,hz,e,l⟩ := step x hx y hy (by omega)
      exact ⟨z,hz,e,by omega⟩
    · intro x hx y hy z hz e f
      have := tri x hx y hy z hz
      omega
    · intro x hx y hy ne
      obtain ⟨z,hz,e,l⟩ := step x hx y hy ne
      exact ⟨z,hz,e,by omega⟩
  · unfold total OMA.S_chemical_graph_minimum_wiener_index_four_regular.wiener
    rw [← Carbon.sumFin]
    simp only [← Carbon.sumFin (n:=n), t, val]

end LowerBridge

namespace Carbon.Splits

def L2 (n : Nat) : Nat :=
  if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
  else if n ≤ 41 then n*(3*n-23)/2 + 5 else n*(3*n-23)/2 + (2*n-65)

def L4 (n : Nat) : Nat :=
  if n ≤ 15 then n*(n-3)+1 else if n = 16 then 211 else if n = 17 then 248
  else if n ≤ 41 then n*(3*n-23)/2 + 5 else if n ≤ 50 then n*(3*n-23)/2 + (2*n-31)
  else if n ≤ 55 then n*(3*n-23)/2 + (4*n-118) else n*(3*n-23)/2 + (3*n-69)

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


end Carbon.Splits

-- Upper

namespace Carbon

/-- All rows have at most four edges. Every target is reachable by repeatedly
taking a unit edge on which the remaining length bound strictly decreases. -/
structure Route (n : Nat) (g : Table) : Prop where
  zero : ∀ x, x < n → ∀ y, y < n → (g x y = 0 ↔ x = y)
  symm : ∀ x, x < n → ∀ y, y < n → g x y = g y x
  cap : ∀ x, x < n → deg n g x ≤ 4
  step : ∀ x, x < n → ∀ y, y < n → x ≠ y →
    ∃ z, z < n ∧ g x z = 1 ∧ g z y < g x y

def every : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => every n p && p n

theorem checked {n : Nat} {f : Nat → Bool} (h : every n f = true) :
    ∀ x, x < n → f x = true := by
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    intro x hx
    by_cases e : x = n
    · exact e.symm ▸ h.2
    · exact ih h.1 x (by omega)

/-- Each matrix entry is one byte, the low six bits store the first hop,
and the top two bits store the distance for distinct vertices (1–4). -/
def byteAt (n code i j : Nat) := (code >>> (8 * (n * i + j))) % 256
def tab (n code : Nat) : Table := fun i j =>
  if i = j then 0 else byteAt n code i j / 64 + 1
def hop (n code : Nat) : Table := fun i j => byteAt n code i j % 64

def validWith (n code b : Nat) : Bool :=
  let g := tab n code
  let k := hop n code
  decide (total n g + 2 ≤ b) &&
    every n (fun i => decide (deg n g i ≤ 4) &&
      every n (fun j => decide (g i j = g j i) &&
        decide (i = j ∨ (k i j < n ∧ g i (k i j) = 1 ∧ g (k i j) j < g i j))))

def Below (n b : Nat) := ∃ g : Table, Route n g ∧ total n g + 2 ≤ b

theorem unpack {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem ofBound {n code b : Nat} (h : validWith n code b = true) : Below n b := by
  simp only [validWith, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨tab n code, ⟨?_,?_,?_,?_⟩, h.1⟩
  · intro x hx y hy
    simp [tab]
  · intro x hx y hy
    exact of_decide_eq_true (unpack
      (checked (unpack (checked h.2 x hx)).2 y hy)).1
  · intro x hx
    exact of_decide_eq_true (unpack (checked h.2 x hx)).1
  · intro x hx y hy ne
    have z := of_decide_eq_true (unpack
      (checked (unpack (checked h.2 x hx)).2 y hy)).2
    exact ⟨hop n code x y, z.resolve_left ne⟩

def Witness (n : Nat) := Below n (bnd n)

theorem ofValid {n code : Nat} (h : validWith n code (bnd n) = true) : Witness n :=
  ofBound h

end Carbon
-- Cases

/- Explicit graph certificates for the chemical graph conjecture.
   Orders 5–36 from a search using edge swaps. Orders 37–41 from
   M. Prizmic, arXiv 2612.04745, Appendix B, graph6 files in
   https://github.com/markprizmic1-source/preprints/tree/8be7cc79b53e0168f269490ba7957081f962e8a2/transmission-minimal-regular/data
   (ideal_r4_n37 through n40 and allwright_r4_n41). -/
namespace Carbon

-- 5 vertices, Wiener index 10
set_option maxHeartbeats 4000000 in
theorem witness5 : Witness 5 := ofValid (code := 0x30201000400020100040300010004030200000403020100) (by decide +kernel)

-- 6 vertices, Wiener index 18
set_option maxHeartbeats 4000000 in
theorem witness6 : Witness 6 := ofValid (code := 0x403400100050003024000050400020141400403000100054003020000050441020100) (by decide +kernel)

-- 7 vertices, Wiener index 28
set_option maxHeartbeats 4000000 in
theorem witness7 : Witness 7 := ofValid (code := 0x50441400100060004034040000605000302424241050400020141404004030001000640420302000006054241020100) (by decide +kernel)

-- 8 vertices, Wiener index 40
set_option maxHeartbeats 4000000 in
theorem witness8 : Witness 8 := ofValid (code := 0x60545414001000700050444404000070600040343434645060500030242424144050400020141404043040300010007404342030200000706464241020100) (by decide +kernel)

-- 9 vertices, Wiener index 54
set_option maxHeartbeats 4000000 in
theorem witness9 : Witness 9 := ofValid (code := 0x706464641400100080006054545404000080700050444444847460706000403434347464506050003024242414544050400020141404044430403000100084048434203020000080747474241020100) (by decide +kernel)

-- 10 vertices, Wiener index 70
set_option maxHeartbeats 4000000 in
theorem witness10 : Witness 10 := ofValid (code := 0x80741440441440141090007404742420240000908000605454548464641400700054541400100444707060004034343460942454505000302434241424541050400020141440848404304030040000940460643430340000041084606464241020100) (by decide +kernel)

-- 11 vertices, Wiener index 88
set_option maxHeartbeats 4000000 in
theorem witness11 : Witness 11 := ofValid (code := 0x43410745054303410141430008074040430343400041090044064404444101410a0944004244044202424945400842000545420240000a4044440600044446400043430807450500034348450a0944424244040002424941434107064643030001410a400842404048420200004109414906054549410100) (by decide +kernel)

-- 12 vertices, Wiener index 108
set_option maxHeartbeats 4000000 in
theorem witness12 : Witness 12 := ofValid (code := 0x40094249424040490201004000430843484040034801000b4300080747474303484b4b420a09004606464249024a4a494309460006054303464545424847080700054247024545404047460706004047460100404043424342400003020100490a094907474704004444440b48480846064604440044440b0a4b4a45450504444400440b0a4b4a4545050444444400) (by decide +kernel)

-- 13 vertices, Wiener index 130
set_option maxHeartbeats 4000000 in
theorem witness13 : Witness 13 := ofValid (code := 0x450a4542424305430302454a45000a450844480504444845440c0b000940494949404c4c400045450a0046070605474647454a420b40460042064b404202400042444909420041410442020141434849090841004143034301410c0b49094b4141004b4c4c0141430b40474007434b00034340000c444c464242064c04000246440c484c470807434c4303004748454540454007060540464700004a440a4a084141410444480100) (by decide +kernel)

-- 14 vertices, Wiener index 154
set_option maxHeartbeats 4000000 in
theorem witness14 : Witness 14 := ofValid (code := 0x444446094607064704474644474400444509454542050442024442444400400908404848044840440046454000414540060541414001000d0c0b41004b4d4d4c41414c014b46450b454b004306054b0343434b0d4540404d43004d054d034043000d42480a4d084d00484d42024a42470c480a4c080748004c474c4a470d0c0b41414b4d4d4c00414c014b4742484141080742474100020142460c40404c4340064c4c030043004444440a0943434a4a040343004a47420b0a4b4b0742474b42024a00) (by decide +kernel)

-- 15 vertices, Wiener index 180
set_option maxHeartbeats 4000000 in
theorem witness15 : Witness 15 := ofValid (code := 0xd0c450a4a454a4c054d4a4c454c0e00404047444707444e04404744000e4000404e424642064e46400242004540400049090848480549404945000e474e4900094707434e49034743434a44420b0a004b42444b044a02424b4547460b474b00070605464647454b4a0d42480a42080048484d4a02424d4c440c4843440848004804034c43430e4e4e0b4e4b08484800414141014b4d0d46494909464d0641004141014d4a4040400a4a464a064141004101004c470c49470947074c41414100014c4544424543424542430504030200434c0d0c0b434b4b4d434b4d034c4300) (by decide +kernel)

-- 16 vertices, Wiener index 210
set_option maxHeartbeats 4000000 in
theorem witness16 : Witness 16 := ofValid (code := 0x494c0c0b4b094c494c434b03434943490045484448090845440504454849444c45000c4140414c454c0540404101000f480d004f484f0846064d464f464d4d0f44414f000a414a4a4481044f4101444b4840480b0047080747474040484b000f0e414f4147004e0747474e4f4101814c0e4c0c4a0a4e004a424e4e4202424a494545464a0a094a000605464546494a4c444c0c444747420700470442024244430e0d4d8347474e0747004e03434d434b0e40460b404e4e46064e0040464b000f45404f4f404f4245420540000242004348414641484108460643460300014349490d4d0b4b094249424d4b4202004d43440d4d440a834a4a44430403434d00) (by decide +kernel)

-- 17 vertices, Wiener index 247
set_option maxHeartbeats 4000000 in
theorem witness17 : Witness 17 := ofValid (code := 0xf0e810c4c4f4c414c4181414e4e014f10000e4a504a0a80404080404a4e4e5000100f004350824f4282434342420302504f834a4300494a0a09084343834a0349484810505049000b4b0949074b4b47474950474c4a854a0c000a4c854c06054a464546454f0f4f0d4b0b004d4d444b4b044d44444f4c82420d0c4c4d00084c8242424d0248484140800d49804d0900404140414d4901004c4043430c4c444c400043400403444400418143434b0b4b81414300054103450145804042804b0b4b42404006004246024600414a424a474a0a424107414200470201474e4e0e0d47464d4d4d07064647004e46474e4e0e494945440949444505044e00444510505048504644480844064604464400484f0f4f4847454f48080745054747454800) (by decide +kernel)

-- 18 vertices, Wiener index 283
set_option maxHeartbeats 4000000 in
theorem witness18 : Witness 18 := ofValid (code := 0x4e430e4740434743400780474e034e40004e000f0e4f4a410a4a814a4f414e4f4e0141431000500d464350434d4d064646034d5083111050004242425084445144840451025051474f0f42004242474808074f47484f028248404a46424200420a4a404a0646468002400043414342424200814344814441040302014147105050470c89000949074c4789494c504c434a4383484a430a0008454505480383454840804d440d40444909004d444904494d4000114a4d510d4a850a454d00450585514d4551844f0f444f0c444c4544450005044f4c454c4741468147464147094907060046498101414e4e460e48460b864808860646004b4b4b48114f0f514f890b490949514f494b004b4b514e4e4d0e0d0c0b4c8b4d4d4c8b4b4b004b4c4010505080400b5045404545054b4b4b000011418151480c414c4808514c4148514c0100) (by decide +kernel)

-- 19 vertices, Wiener index 323
set_option maxHeartbeats 4000000 in
theorem witness19 : Witness 19 := ofValid (code := 0x114147818148474848080741414751510151120043424040428080435252404243030252004143004a4a0d4d4d0a434a814141430381014d47424a004a8242470a464a070642478202464680404a4a004044450a804a44400504444545008040108040000c0b504b4c4b404b4c504c500048424d42440d004d484808448242044402824d47854d47450d4d00850949074905474945454d4888100f0e5048880048084f4f4e4e504f504e48434346834b480b4800084b064b430383464612524a4a4a4c0c490a09005249894c494c52891252840f444b440b4f4b52004f4b04444f52844140410f404080494f09494f004180494f0100414241420e4b420b4e4b814b41004e8102014e474343470e4c0c474e434c07834e00034c834e511110844450444950094944498404005150515111850f454c0c454f854c4f4f054c510045511252104645508545504652520605855045004651114d460e0d4d4d4e468686064e4e51514600) (by decide +kernel)

-- 20 vertices, Wiener index 370
set_option maxHeartbeats 4000000 in
theorem witness20 : Witness 20 := ofValid (code := 0x464d4d46460d4147474741070681818141014d46008043464640404840800880064843034348004d82004d0f490d494f420982494f824f4202424d4d434d004b0e0d830b834e4b4b4e4e430343834d4646114b004651440b84514b4b0644044451848446464910460050495045094549060545508585851340111051500040504051805353808050515300414049804449400081400941498044044441010047484f100f50508700474708074f484f508748874740428082454040470047450780054542024200478c114e510e510c47470087074e4e4c8c514c4c4112814b4b4581410b4581004b52054552410152138a494b4b4953490b0a094b00534a898a4a534a13124f4e0f0e538e4f8e4e5253004e4f528f53528848844e440e8a44480a4e084a4e0004444a484a8c434f430f45830c4f454c45854f050003434c4c82124210445050445042825282524404000242524143114351835141810a51414a814a430300014a134842828288530c48424c085353484c4202004c4d124d4d8c8a0d0c8a0a4c524a524a4c524a4c00) (by decide +kernel)

-- 21 vertices, Wiener index 420
set_option maxHeartbeats 4000000 in
theorem witness21 : Witness 21 := ofValid (code := 0x4b124243438243520b4b82824b524252030282424b00814949414940800b4b09404b4141808040010014860044464c4c440c5444844c460684045454468442494400490f49444f82440982848442044f024f4243494649004349434883480908460686830383464843414c1143004c430c8181514c814141510351018185494c49494c00470c4745094c07470585874545854340444443434700804744804007478004034080005288124f480f0e880088484e084e524e524f884f481413548a8793474787000a534a07474a4a545453534b4b444448844544480b0084084b8405048445454890138e1110510e8e4e538e00504e504e515051535380404c80104c4c400c4a0a500080504a4a504080004b4b468d46860e0d4e0b4b4e8600064e4d4d8b464d5241128110414747524781505007004152508101814241814281410e824e4a0a4e4a4e41004a81020142528a12118a518a0d524a0a514a4d524a004d518a4d148d544f100f8d0d4f548d50504d508f4d00544f4d1440541180514540805445514080850551540045008513464f460f45864f53455385460605854f450053421382424882820d48534853084d88424d4d025300) (by decide +kernel)

-- 22 vertices, Wiener index 473
set_option maxHeartbeats 4000000 in
theorem witness22 : Witness 22 := ofValid (code := 0x1413534a4141535453410a5481548a81814a81014a1500554d478787470d4989550949074787498d4d554d155500128e524e0e520c4c554c4e4e8c8c8c528c554c534d1300501043530d5383438d508d834383034d504d4a478750001082474282420a8250074782424a02504a4181521211004148528141514808518848815251019141814e438141000e83814143444e4e444304034401835347135347480f008753888748080747484f4f874f8754145212425282920040424054925440804252028200534913538089895340000b40094980404b49804b4b0041814c8142414181420c00814c45824505424502014c1555554311514383404080008083514043800351550054144c8884484448540c4c8c0008544448048444844c89494e5050104e0e8949458509004e4505494585508554144e8e11514e0e54868651544e0006464686518e46804780804785444740404540444507000504454484008386834383484348834b0b43480846060046034b4b468949898242820f4f424942820949460646004f024f464a8a52124a520f4f5285450a85458545054f00854f4a8b4d8b4d115144840d4b0b51448451444b0484004b4d1555555050100f4f8b4b0b558b508f8b4b4f4f4b008b4a4d4c4d4a8a86860d0c4c0a4c86460646464a4d8a00) (by decide +kernel)

-- 23 vertices, Wiener index 529
set_option maxHeartbeats 4000000 in
theorem witness23 : Witness 23 := ofValid (code := 0x434413534646538444538343838344068604034346834300818141814949414883484309088341488303430149448000844b40804e0e448b0b40404b44804e04804b4e00168f8f00128c4c0f4f8c0c52524f8c4f564c56564c528f53414b1300818153414a530b0a814b8b41818a4a4b014a46804085800046474580458040404507060547804746004649894c86460049860d0c8c4d094d86064c4d864c464953494e13534749000e87538789098907874e4787474e498141144f4145810f00854554814f454f41055481850154444844844a841084840050480a5008445048044a84884a538282135345105345500042825045425005824202858582481452128282825448420052880842924854420252544343405212404d80800d835200404d8080804d034352008f15404f8040100f4f5050804000554f508080558f55008d154b854b454d85450d450b4d55008585054d554b55854482444f8211820f4f444242824f820051510442028f5116418156411110814150508181508151005156569001518c484e4c88114c4e0e480c4888880851510088884c4e51168d14568d474d47540d87544d874d0756870056479454161582564a828282954a42420a5555425682560002554a43434b4c4b474c4787830c0b43834b07834c470300838346154e521246464e0e86865252555586064e86559200868a4914894a114949544a89540a0989515151544a8a8900) (by decide +kernel)

-- 24 vertices, Wiener index 588
set_option maxHeartbeats 4000000 in
theorem witness24 : Witness 24 := ofValid (code := 0x818114418141814454818141440944495449048949015482001595554b4848558242820b4b42088255824842024b8286160046138686530f864f46568686564606534f8656534f17864600804e8640400e4e468e86578046064e5740805700415515810081411055458181414545505055058190850150874b874e87008347830e4e430b4b478707474e8b03434b4341488181418100484d4d0d0c414c8108884c81484c4d01888048534013474800408080808788470807475348408053004455154055804d40004d0d808444844480558404404d8400548d851445124d854d000d855245458d52540585524d855482424f4e8e4e118f0f0e0051828e4251828e4e4f4202514f8683464686431183838351004a0a835146064a4a0343514341165681411241818a52814a000a8156528a4a4a52560192444b8484454b4c844445840c0b004544854c05044c854b841742825745478247824542828245008207470557420257824416568450901110449151515644840050908404905651504986464650128610865289465286095000064989524989505455151455474c4755548c0c874c47870700878c4c878c544989534e134e8a538a0e4e4a4a0a098a4989004a8949538e17484f57888a48480f8a4f4a4a0a5708888a4a008a88574f8042804080124c404052420c524c4280524c828000028c004916568389434d834d4d0d43568309564983498903008943174b5357134b1153918b51510b4b57518b9153578b8b009354834f14504383100f544f43838383505054904f03439000) (by decide +kernel)

-- 25 vertices, Wiener index 650
set_option maxHeartbeats 4000000 in
theorem witness25 : Witness 25 := ofValid (code := 0x178280804b4b4057808b42400b5780424b8280574002420018004450848a508a108a4a844a580a4a4484445004845884588144004141858147454547814547848144074405048141018581504100414950491043838183894909438181508103410143818641410086121152864646865286515251068146814101514b898b4989004b49890f4f0d4d0b49098b4b4d4f8d4f4d89894b508850144b005410888b88900b908b084b545048484854884080474914495400898047804047490980075480874080540057174515528512920045858545525755528592055755925585838545438e13838345000e5345534e53434e4e058303838343874a478a464f86478a0f00464a470a4a8607064f464f86868742828282461382868c5346000c534c534286064c468202424c404a4580804d854045454a0d00800a4a80804d0585404d85001858479252131247525347539300875352078787879258875857178c4989499749574e0e4c0c890009974e4e4c57898c894c8a4a91155113911155534a534a530a0095518a8a8a55935551424444435282128352438342825284830084448304030242434b8b1691514b4b118b4e0e8b8e0b4e518b004e56568e8b565184444494144d5454844e0e0d4d8d4e8d444e008404844d548d8c501650904f508c100f4f4c0c8f4c8c8f568c00564f8c564c5717168846864886578646468688579708560656004848568840808815804f4840550f4f80408080550880884f480048550018584141414d488181888d0d4d588d8108814d8148480001584282161514825454559594428282955542565456565502008218588c43518383118343834c0c584c5143518c4c8303588300) (by decide +kernel)

-- 26 vertices, Wiener index 715
set_option maxHeartbeats 4000000 in
theorem witness26 : Witness 26 := ofValid (code := 0x838c43468546854c838545430c464c458345060543034c838384001784155795125555959584849244445252558404445757528218004158144258819454418142415442815481815881020182438141008881134881485341438341488308815381430353018346185886009046581110505150514690915086068658868686518757178a8f004f478a4f0f4f874a470a874a0787474a8a57578746824216464f0096824f0f4f864246824256860682825602568287185848584788004048878040804748400807874758808087004c558c8e158c8c4000554e0e400c804c408080554e80804c4e008d558f48154f4f4855000f4f0d884d488d0888558f884d8f884d8e905453501413904e10000e508e8e548e5054534e9490534e8e45814141514f4f85114f0f008151418f4581458105858181015143808b43508b83404010508000800b8340504b4b804303804b0019824282514a428a118a82519100990a424a8a59594a590282514681414146474647814d81410d86008787810706478d4d81014d4c445448841488484c48548c840c94004408548c8404444c888445444282808242404080824540428044008045820504440282008a528a16504a56128a105090504a900a8a005290924a568a56524552548b8b148b12858b54454b850b544552004b058585854b5219558b53158b138b5555538b4b590b9993934b00599559534b8b1987878e8e4789474e8e4e0e8759478709870759004959494e4943185843584a835889838a89434a830a094a898349000349834919448416848456848d4d8d960d594d4444568d5959040084564d4c5717538c5713894c935389890c934c098c89534949890057498b5717168b57568b4e8b4e0e4b8e0b968e564b4b4e965657008b8952898d51928912114d8d510d514d890952528d49494d498d00) (by decide +kernel)

-- 27 vertices, Wiener index 783
set_option maxHeartbeats 4000000 in
theorem witness27 : Witness 27 := ofValid (code := 0x51528e8e8f8f5212114e0f0e8f5152914e4e918e8e4f4f4f8e5151004d8d4747478b4b114b8b8b0d510b8d878b07874d4d4b878751524d004949941452128d898d490d89528d0989548d4d4d5492895484844900494c8913534c844449440c9353094c894484048453898c8947494900474781898141814945858145094507810585854101418247874c47004742824c464286860c8646874c07068646820242828047189847470080584080438358804340584307808083038040005292521782428a00128a8242928a57520a578a824a4a578202424a1a4b185398935813005a4b5a5a58930b53588b8b8b93934b538b931a19804c804c40805a00805a5a590c59408c4c5980808c808040004e4b8b86414681814b8100810e86860b464e4e810681464b4101411a838344824243425a5a82005a44824382844382448304030242821a904949498888895a5a105a0088485088090889504889489050908419184445845884585984448500845945584559440504848485855151971788158857911188884888008888570855554857485591515219529290904352125910435059830090904359508383038350838080805345464013534046868545808600854580060546805340004e96181716965857588e4e8e0e58578e96004e568e56578e9656964e83834c454c4385834c4e430e450c43454e008385058303838583991954951615149594599594965955599456940055569554555654848484448a158a4a8a8a1044504455500a848a55004a048455504a884d4d881688884a8a888888480d48880a5608564a004d488a564a4f4d4d178d468d578d8d460f860d578646578d86064d004f4f86864f4b54888888148b4b884b0f4888480b888808548b484f004f8b544f959353411581135381410f818f558153818f5555814f4f0001418080808216424042824010425096805040569056505682800200005151548a4181144a8a114181818a51810a818a544a4a8a54410100) (by decide +kernel)

-- 28 vertices, Wiener index 854
set_option maxHeartbeats 4000000 in
theorem witness28 : Witness 28 := ofValid (code := 0x50824848415042418848108282508142814108818181824202018850001918981650599659961059905056995690589096969858905658941a005a545a4f148f12525a0f8f52924f4f8f92928f525494549a8f481a5a00485a40808888485a8040804380838008804383400343880048885448008585141345488893938545538845085385055485545388411a5a5a8100819a418a4a5a4a8a8c0c810a41814c4a4c8a4c81019a50504f4089890080898980100f4050894f4f098080494940808f49004259198217998400575944825982848242849757448257044202824441818b9717418157008787814b4b47470b81415707815747874b01878d591991458585598500114d594d0d458d5145514d8505518599858d48885248484a8444841200884a8452848a0a8a08444a5204888488441b1a5a5a9b5a159a8d4d8d00554d0d8d8d95555b4d8d8d8d9a5b5b558b5919958b4a15594b594a55004b8b8a0b0a558a8b4a958a8a4b8a558b808b408b8640804b4d804d4b000d860b4646804d068640464b86005050528e87875087471252108e0e00474e8e8e90074e5247878e874e83568543451685834745858796834700835645830743054703435683428f4f82538f4f42138e8f820f0e4e82004f8e82534e93824202534e91564f8691164f8f8f51118f0f4686564f0046519106865146865686418185864541158541458555554685458146008181060595468101551b589118179198575751115b919891979751970091915751585b5b588d8c8484534c8444134d444d934d0d0c53848c84008c4c044c84534483838a43894a498389894a894a0e4e434e0a09838300498a0343494e898c528c174c4957571252898989520c978909574c49008c4c8c49899180544054874014475111808040474780518051078087008054870042588218824c8642828c86828246860c424646584c064c82000282581b83544354838b144b94945b4b4b8b430b83835b8343835403005b831b569696531649931389965b898993565356095b53494993895b0089955884188498154484844455550e4e844e845558444e950458849500) (by decide +kernel)

-- 29 vertices, Wiener index 928
set_option maxHeartbeats 4000000 in
theorem witness29 : Witness 29 := ofValid (code := 0x935353438483845013905310444383834483448390435004039050909a001a825a9a1682525a1252825656424292965a925682429696029252531b005318495b8998135b538989989b588958098993939349585b49895385530086178557851393534597864685468557574506058646458586435a1a83008a834a4c5a8c8a834c43830c830a5a834a438a83034c4a8a89894919890088158859888889554855954855090895595949889549488e1b5b87878e004f4e875b47870f0e8f4f87478f4e078e474f4e5b878e8f8d8a574a174f008f978d8a8a0f8f0d4f8d0a57574a4d8a4f8a4d4a4d50528c904c8e4e8c00901252104c0e8c0c8e8c904e8e8e508c4e4c50521c5a1a195a599199910051115c9c9c999a51915a915159595c5c999a91911b5b9194805b801451001154945440545180804051809191945b400053525353878b4787521312008787878b920b478b4b074b474b8b8787521c85814581818581145c548500945481549c4141814585055c5c450141445684954c5516154c848c84840056550c4455448456848c04844c8495435683834348168814835488545600835448838808564394830394884886428246825582158086408080558000424655804082064286460240008f425882188f4f4f14985494540f5442008f588f948282424f5802948244918446864884848851511184444846840091440851068604468684488187588718554715818781474155875558870041810795478158870141445a1a575a178457815a818441449781844441005781848104849a01418b8097578e174e574e8b404b808b0e408e0b8057008b4b974b4e80400085568a454a85164a855151114556568585510a8a91008505918a454a8a438d83194359834d83598b4b838b430d830b838b4b8b00594b034d8d4d50428219825947825059824710828742428747909907590090900250821c89498989494f4f8f5c8b4b5c0f8b8b4f0b89094b8b4b9c005c8f49891c8e584618864e864e5c8e865c8e0e46584658984e8e06865c00869886851b5b454c855b4d4c855b85454c8c0d0c8d859b8d454d058c8c00854d508049894a498a4a50894080108980408a800a09404a8050498a800000815281888148884d52921252418d480d8d48414108814d8181884d0100) (by decide +kernel)

-- 30 vertices, Wiener index 1005
set_option maxHeartbeats 4000000 in
theorem witness30 : Witness 30 := ofValid (code := 0x8484864d4986844649468986868d440d4d89460984440689044d8444498000804c4b808180414b8b404b8180814c0c0b40404181804c4181800100878a004a475187478a91514f114f0f87878a510a8a8a074a87474f8f874a8a4c4a005797178c57488a8a8a8c88884c0c880a88088a4a4c884857484a4d4b4757008b1747574b87874b9787870d4d0b878b8b078d87474d57878b4989518282004282504951421110504289905189098991895082820290499595991a194200821599824282558242595a595a825a5955958282025582878547854785870085451312534552538545858785850753054792528752464186575750178600814690861050818681814686418106504181570181494b8b484b498845850085854b45858885450b880908858905884889484946915186915186164691005611868e0e86965146868e5606564e4e4e868680404f808242421682805600824f0f428f808040408f568056824f028000934b1b9b4b188b53934b139300585b538b8b0b5b588b5b538b9393588b8b95854f85951855451545854f58000f8f8545858f5885855505954f58558f83921b8383509052508383125b10004343839b5b90435b905083035283524484838282424253828313425382430043839393824344539304030244821d4c834c199d598c9983838399834343000c598c5d43595d4c5d0383838c4d1c9a1a4d855a45854585859c45858d0d005c5a855a858d058d4d9a5c5c941c5194195159919914519c11919191595c009154545991549994915c5c46401b1a9a805a80468046405b865b86865a8000405a5b069a869a8080001d4080809418988098149840585880985d80544000549d5d545d945880008141831a83945a944114838394814343435a545a5400818154410383018144841b99199b5916849656565b965b445996595b848400845604848444961d8a4a4a95935553159d138a53558a535d8a930a5d8a8a00935d9393554a8c4c904c8c508c1650145656901050964c0c548c5454569000968c908c8c1d414781478e814741814e878781870e5d8181875d41075d87004e4e01814d884f484d8e888e88484e4f8e4f0f0e0d4d888888088d8d884e004e488f8e9292575718175257984e125858520e8e979792588e8e8e924e4e008e52441c8448849555841548849c9c558844845c5c888408445588044884005c491c4a4a9c498a528a498a1289895292895c5c0a09898a4a898992525c00) (by decide +kernel)

-- 31 vertices, Wiener index 1085
set_option maxHeartbeats 4000000 in
theorem witness31 : Witness 31 := ofValid (code := 0x8e5a1b1a194e5a5b8e4e595a8e999b0e5b59598e9a998e9a4e998e5b8e8e8500858f80804040504585409080100f454f4550854f808080058f50854f005a8900561a9a895a161595955a95564995898995550955494955969689569a1e8d56005e5e968216968d4d8d82564d5e0d428282828d824282424d02568d1e971c5e005e92175c5c92921257929c5e92929e975c5252579c9752979c571e8b9e5e5e008c938b8b8b138c8b4b935e530c0b4b8c534c8b4c4b8b4c8b534e40818180800040418e4e40478080410e8047818e478007804e41878101005a405a861a8040009a8651405a1180808080868646465180068051914680005b501c1b5c90419c005c909b90811041815b9b50905c9c819b9041505b018185451c9c5c8585885c004a48484885854588454a0a5c08854a058888859c854e838a83838a4e51834a0083431143830e438e4a0a8a51834a4e51038a8e8e5940884d801940408d4888004848804d800d5959888d08808080884d8d80005a835a831a87475a8348434800484383834347838347080787878803878787949788845784841784481448480084845488844454970888578804544444578b1d5656834b969d168b43834383005d83438b0b4b9683838b5d4b038b565d8d1d494d898d418941898d4d89815d00810d898189098d49495d414d81015d1e45855e5e5e189498451498945485850094459454988558940594548558585b4f8f1b83538f935b9343134383430f83009383834f53838f8f8f035b4f535945854287194782824585594782858545820059824785074205428702828559508a8499198484504a4a59904410848a9059000a8a84994a8a04504444908b8b5586864b94468b15148b94544b865494860b0046558606554b54468b869c4f1c865c8747465c5c868f47868f0f874f47864600870706878687464f86929355935253925195155113121192939153929155920052915551529191538c89498c524c18898989928c1292924958890c8c89095200494c8c524c58588289494257828917824a4a9789578a498a82424a0a098a490082428a0282574e1d558c8e4c4e9d95154e8c8c8e5d5d0e9d0c8c558c554c8c008c8e4c8e5d82818142914b4151418b518b91114b418181420b4b8151814282008b0201818d50904d528d92925092144d1254104d540d9250548d5252949090008d8d8d5b8c861b864c84465b86848c8c4484848c5b0c444646844c064c049b004486964f5656968418841696848f9844560f584f8444844f8458848f048f440058931d9793575318179893971393575d5d5853939397975358575d9793975800) (by decide +kernel)

-- 32 vertices, Wiener index 1168
set_option maxHeartbeats 4000000 in
theorem witness32 : Witness 32 := ofValid (code := 0x1e1d9d9152519e5e9e919d9e1211925291515e5d5d9d9d5291925d5e5191921f005f83839f434317438c834c5f5f8c97839f0c9783574c4c83578c03578c831f5f004a4b4b4a8b848484448b5f5f8a84848a840b0a4b449f8b44048a8b4a848a894a0089894a8949168a5649908a1090508a89490a098a5056898a56894a5082824b8b004b821842984282588b4298988b82480b884b08828b82485802485852924b864b004e868b4692864612864e520e46860b8b4b8b52064e8b868b868e51434a4a834e004383438a83838e114e8e0e51838a0a8a8a8e834e8a03514a8383439b801b9343008343804013808340408080535b83535b80538080035b9b005e1e85494285828200894282498542854545825e49890982828905455e0282858343941c83464343830054144686835c86834683865c5c949406945403948654828281814287818242540014874742478187414782418241078182549402015484964456809696408416150080809540408080848484964455564404565555008c4c89495846981849468c86008686898686460c4989094c4c06898c588986581f5f5f879a1a9a8f8f9a478787005f470f5a4f475a9f9a87075a4f8f9f87874f1f5f5f99428d1982428d42828d5f00994d590d9f82598282824d829f59024d8d87879c1c804e4e408e5c474080478e00400e80478e5c5c87078e4e808087870052858580805285404580804080124d4000450d92928d8585524d054580854d00998585509a1a1990459090859a5a5910450085905a598585505a05455985995051918181814651868f464181464f118f0f8600818641864181064f818651014f5e1e888748879e535e93478713479e478787880088885308075388485e8748875d891d491b1a9a5b49899b9d495a9b899a5a9a89005d095b9a5a895d9b5b9b9b5d991d1c819919999c5c41819c9d595c815941815d005c418181995d5981019c8b574b1c4b4b9c53175c979c138b975c978b93530b5c008b9353578b93579c93844c44811b9b815b848441444c8c818c8184410c5b418c004c8144048c5b0184524c92508c52908c8c9015554c1292105250920c92908c4c008c908c8c5555508d939a56931a8d5393168d56135a4d964d5a0d535a8d538d93008d96568d4d8d8457448e844e4e8f17848444974f8e4e0f0e4f84848457448e8e00048e57844f5d851d94488585884554541488859d85454585485d5d850888940500948548545e1e9956589619185e169656589e59969859965e985996989e56999600989958515791971b9b515b1795155597911195919151955b91575b55915795910055958a884a4a488d4a88958a1555888d4d8a4d8a0d48880a8a08554d88488a55008d8f989450588f90188f545414584f8f100f504f9098909094508f4f5458948f00) (by decide +kernel)

-- 33 vertices, Wiener index 1254
set_option maxHeartbeats 4000000 in
theorem witness33 : Witness 33 := ofValid (code := 0x9b4649861b8989465b861589469b869b8689895b8695095549068655555b4986970040575757408e45174e858e80978580400e459780858e4e8580054580804e0046400080824240484680824888464286424048828280828608880680808002880049579a0057571a5494175489149797895a9a898954899409944989975a8997495a935792570057971992179999591312539253979392525297595953979293529293205742575700828ca01782604c97428c428c97820c824c60828c60978c4c02a0828440401d9d90009d845d50445d808484104080508480445d809080440480509d00878848541c949400945c5448145c5c8787874847549c944708078887884788878846454696868685960085168556464b85564b5645960b858686850605458b864b855b1f9b1d1c1b5d5c9f009d9b5d5c5c9c9b9c5f9f5b9c9b5d9c9c9b5f9d9b5b9d5f984e8e5494905054188e008e1498908e10980e505458948e4e9058589094504e8e208448848860444884a088008383848484434883438344600843604404038888838c96991d594c5d19565d168c00998c8c568c56960c964c5d595996968c4c8c969d468f469c1c868f5c465c86869c005c11910f91518f4f5186868f0686914f86514f829c429c1c42825c4b5c828a8a5c004a424b8b824a0b0a8b829c828a4a8a024b8281819381538a8a8d8193818a8a134a004d53410d4a410a41814d534d4a8a8a0193828d425a82421a8d5682169a568d424d009a560d8282828d824d824d5a8d028d5a83404080538340834b808b4383134b5380008083430b8383804353808003804b00811f4881889f9648565f16485681814156810081964181410881885f888888015f8745908787905047458550858751901110878500878551478707850545475051855b9b9b548a1b8a54945b544314834a4a9443948300830a8383439b8a4a035b8a8381818f8152928f921892588f984f1241920f41818f00524181815858924f52014f84849284524c448c848c8c444c511211848c91510c520091848c9144044c5251842081a01d87605d47815d81605d8181418781414787418100810760879d47a0019d554e1e99599595198e8e4e155999998e8e950e99958e958e00595e8e55555e4e5e498d9949598389198d898d435983994d4d43890d438383095900894d83038d498320981ea053609e93189358609813935398539893a05893605ea0005898935e935e841f98849f9f448d185f5844988d844d4d985f0d8458448d844d580004848d8d5f5545955a8a8a1a95458585158a8a4a4a5a9585454a850a955585850500558a8a5a558f8f87874c8f478f8c8c154c4f8c87870f95470c4f4c4755078f8755008c874f5b9b1e90521b5092905b509b90921290109290505b52529b5e905e90909b00925e494e8e498b8989894b894e8989514b118e4b0e51910b51094e49898b91898b008b9e1f1e5a8f9e1a9e8f5f9a8f9a4f8f8f5a0f5f9a8f4f9a9a5e8f5e5f5a4f5e8f00) (by decide +kernel)

-- 34 vertices, Wiener index 1343
set_option maxHeartbeats 4000000 in
theorem witness34 : Witness 34 := ofValid (code := 0x88481e1d5d85889d855e5e489e9d8585889e455d5d458585085e45059d889e4885810081578141978a8157174281978242814a81824a82970a8a41974a8a57410201424888008888881b1a505a9a50489b5a9a5b10905b5a9a885088089090885b8890488821579600618797974757171687478796965656a1a1974796876107a1615796569796218d8d61001c8c4d5c8d8ca18c8c4c8c5c8d9c8d0d0ca14d4d619c8c614c9c8c5c4c5d4181991d0051991981819181915981115951915d5d99819d4159519191418101918e841f848451005f918444918e44844e115f510e8e448e914e5f84514e048e8e91848d8d1f984d8d5f005318589f8d8d13539f5f988d0d53584d4d5f938d989358939893879050475c1c905300878750874713535c1087939053475087900790878793905c938b575a579a83971a8b0017834b835a43839a43835a970b978b834b8b4b570383438b5e20841e84a044589e18005e98448498849e848498445860849e5ea09804586060845e42501e9e8f8f90508f5e00824f82424f100f8290829e508f905e829e8f4f02824248804888808888888b4b8b80004980808088894949400b8009084b404b808840480087848447848744894784444f490084894f870f49494447890989078f87044f8f8f848c925a994c598c1a195a8c928c8c0012995992525a0c9999929a598c924c5252924c8e428e8293834e5353438242828313008382430e8e5383824e8393824e8e0302434286865b8f5c1c1b9b5c8f9b4f864f9c8f00860f5b868686468f9b8f06465b4f865c46964a1f568a595f5f199f8a169f9659968a00569f4a99990a8a5f594a8a9f96568a8a9683915691515183914383169414834311560083949483915483545191540356439145925b85859b1b8992859b92494952125b9b89004992458509858545055b525292855d4a5a9d1d5d891a8a5a8a8a49495a898a4a8949005d890a0989894a89899a8a8a895d8084841d5d44535384448040441353809384845d00808080808440800493409d0045989547858785584718588715478785858787459595008555550745058758959555862050904d86864d508d6050868d8da0461086860d8686004d90900646a0a06060468d8d8d944d8d4e4d948d949415148d4e8e8d540e0d8d554d0055548d4e548e8e955521411f6161415f5f8181819f15959f81815f81959595558155009595619f418101555e9e991e9959948b194b5e5e4b1459999459548b94940b99548b008b4b548b9e998b454a8a858051518a8a858a8040918080114a51454a40450a80808500058091408a0021868e6161864e8b8b4b8ba14b8b8e4e4686860e86860b464e614b06008e8b86a1468c575b574c8c1b8c8c5717948c144c8c5b9b545b8c0c9497549b548c9b00948c974c8141818f81418f588118584f814f52124f8f0f52989258818f418f8f928f005201929620965680a09292929260164096521280565652a040806080809640808052006000482048885c1c88835c436083488383435c8843839c9c836088089c9c88a003600088864295824c86868c8c958242158c4c4246828282860c554655559506464c82028200) (by decide +kernel)

-- 35 vertices, Wiener index 1435
set_option maxHeartbeats 4000000 in
theorem witness35 : Witness 35 := ofValid (code := 0x9c5f1f1e5e1c9c5f5f5151915c5c9f9e119e5e91919c9c9c919c51915c91915e919f95004e8e8383551b83554e4383155b958e839b430e43959b4e8355838e8e83038e5b5b5f4e001f9f809f405f5f4e864686809f8686409f0e4086804e864646068e8e8080800022992000629962a01a19a09a9959a25959625a5a60a0999a999999a060a25a9a9a9960228fa262001d629d4f9d428f9d825d8f5d62420f825d82829d4f428f828f8f4f0282825e8d8d921e0054549e529e8d52921492128d8d5e920d5492528d944d8d92924d5e944d2255a26262540054a255a2a285151485856285858594544545455585950585959585949421408094545400808141a181611441948140a161405441a1819480808194618001005f8f5f1f4f8f9f90005f9044849f84848484100f848f4450444f848f9f84044f5090505f555f1f925255935f00939252159213129f9f9392925392525355939292929595539f514e4e8e4282914182810051818281418e1142820e9181414e81425182818e8e02018151439684838391834496510016838484561184438343445644838451568404039191839797468692528b8b8b528b170086928b12574b978686860b52864646064b5757864b865c21885988991c61991988a188005c59599c88a161a1489c99990888485c88614899a15c5b9b9c5d1d1c1b8c8c9b8c9d5c004c5d9c9b9d9b5d0c9b8c8c4c9d8c5c4c9b8c5b5b99819959898c89418919418c81594c005981814981890c4189094c4989494c89810181998a8a595d1d8a9d8a198a5616595d590096969d4a5d8a560a8a9696564a4a969d969d229787626287629897a2181757a2a287970098875847979797478707478757575858878280405a42808b401a9a428b4b82808b8b82005a8040820b8b8b4280804b5a80024b005e439a5a1e5e89831a899e4383839e499e835a008343898989099e4989495a035e898398212060988a8a618a8a188a8a61a1984a5898a100a08a8a0a8a9898604a4a61585860874340805d1d9d40809d874383835d875d47404380009d809d4787074787830380800094888884885454544453884484481413848484848494009344530888488404844853948581909090964541508141561685814156811085819081004545908556058596500150854e4e849252458e44524e4452858484128484840e924445004584858e0504848e858e858f878f4f8745934f538787858585138547850f85475345450087074705854f8f5387825546864282558c8255428646154c4c8682428282860c828c86004606954c95028282518d4686894d898d8989515146868d4986118d49860d8686890946000649914d86894d87882060888788a0a088875616488887564788876047485696470807008788874896605c8a8a9c898a1c8b89898a8a4b5c5c494a894b494a89890b0a099c4989004a898b4b8b978a8a5a9a8a8a8c1a8a8a17578c4c4c4a575a5a4a970c8a0a8a4c978c4a00578c8c9a8f218d8f4f4da1614fa1971757618d8f8d578d0f610d9797974fa14d8d8f57008fa14d5e8888901e5e889050881898884888889e58105e58904850989e08884890889e005850985b9893989b8b1b8b53188b4b935b138b584b93589b530b8b5393938b4b939b58005ba05b20608d4d9b1b50a0908d909b5b9b8d8d108d600d9b50a08d904d6090904d505b00) (by decide +kernel)

-- 36 vertices, Wiener index 1530
set_option maxHeartbeats 4000000 in
theorem witness36 : Witness 36 := ofValid (code := 0x898a49951e959e95894a498a5e158a8a8a4a55895e95554a0a09895e5589898949899e8b009b41819b818b1b588b189b8b814b98818b5b815b8b4b0b4b588198415b81589801419185008d918d1d5d4591459d51858d9d855111854d850d4d8d5185854d5d05855d459d9149418f008189814f814848494f88814888818f880f814f8f818809088f41888189490141868686860056468697975393171646561397575757969786969396939306935353564686238e87a35600874e4e87a387961663568747878e870e47879663639607968e8e47568e4e868321864683001c9c8383438686465c438361865c5c61869ca1839c4306618303a146868e8e5d4f8f4e1d004e94949d4f549d149d8e8f8e0f0e4f8f54948f548e5d8e8e5d948e4e8e2245a2904e854e005045625085508e858e85108e0e8590628585858e900585a245624e9058924890929888500048185088504888125210889092908888580852908892589888524a854548538a8588454800888a858a4813884a858885858a4a0a850893930553534588934922834983834383621a83009a89899a435a9a5a89a283a26289095a438389830349629a9090514f1f9f8f4f50509190005f508f5f5111100f8f4f8f91518f8f8f5f909f9f9f8f915e9482821f1e9454829482825f009e145f9e9f9f945e9e82549442545e5f42429e029f8223868686466346865050a3905086008c869090108c904c0c4c6363908c06904c868c46868b4b9c4856565c1c8b48488896168b0088888b885c5c8b4b0b4b88089696888b9c56889c998383991f834383998319435f5f84990083999f9f84834484598359435f5904034484448780518091478780801a915a51879a9a8000115a8740478091519a5a07809140478040004a8a2197578a619797524a9217978a8a8a1200575792618a4a0a8a8a5297619292a19252555b9797579595971b1a9a5a1797159a975a5700575b95559595955a9a555b959a9b959aa0a04d20578d5c1c9797a0a017978d5c978d5757005c0d4d8d9760604d978d8d8da0609c5e5b9b809e1e5c1c1b809b9b9b5e9b5c8040805b5c009c809b9e9e9c5e805b409c804000878c214f8f47614fa187a1874f874c8c8747618c0f87000c4c8c8f8f078c614c478c8f87554b4d8d848d8d8b8b95848b8d84154b44848b554d840d000b4b848b4d558404844484444a228a94948a945462944a628a544c148a8a4a8c8c944c0c000a8a548c8c8a4ca28c628c234b51999163918b8b91198b518b634b5951119191a38b4b0b00635991a3598b99998b9123588220826398a082588218a04263828298a39860a3a0829863006098a04242580260829994992094949454991a195a9a549a14595a995a6094a094545960009aa059999994609a5e834d8d831e43839e5283438d5e8d9e431252924d5e0d4d8d92839200838d83039e925255415d411f951d5d81959f815f5f159d5f819d5581819555819581819d009d815d9f0141825b21828282619b1b9919829b429b8259a1615ba15b618299594259a1a1004299029b8282808280538093808080538293424c821340808c8c404c0c4c8c4293808042005302400087585d9853471d5d9858531893879d9d134787988787478798935893075d93530093988749854549565685964589454996168456448485858984844484850985969605048400844486228620468046806280a062868646a0804080866040a08062a260608006a240868000008e419241814e814e4e5284819284818e4412528e810e8444819281815241840484440100) (by decide +kernel)

-- 37 vertices, Wiener index 1628
set_option maxHeartbeats 4000000 in
theorem witness37 : Witness 37 := ofValid (code := 0x94942161919d1d61919151a154949414545d11919151a1515d9491549da194615d91949d97004f8f8f8f5a95959a1a5a951757155755558f8f0f4f55959a57958f955a9a4f979a958f884f0060201f88889f608fa060889f8f48888f8f8f0f4fa05f488f8808885f484f5f88a08f24846000209c9c641c609ca060849c9c64a4a4645c44845ca4a44484a0845c9c048484844461a2222100629ba1611b9b5b18985898a19b9b9b9862a258a2a29b98625ba1986198585b98838622866200864346a246868383438c8c4c834c83628c860c838c4c6286064683038383438b5a8b90819a004b50411a5a9090508181418b901090508b810b8b4b4b815a8b818181014124928364a4434b00a4928ba483834352649212648392528b830b8b4b4b52838b830383834361868621614650a100a146864d90504da18d8d901090500d868d8d4d8686064661868690a19999606020a04187a00059196087a0818141475981a087a0818147878707874781815901419923868699461e9e4659001999639e63a39ea3595e639986865ea39e86860646a386595e99515a9b915b915a919a1b1a00429a829a9191911191915182519a9b91825b5a428282025b42a08d6060209696964d6082420056164d968d8d8256a0960d8d8d8d4d8282824282560282425423948a96969694968a63a35600166314548a945663968a8a8a0a4a544aa38a4a5696948a835783905843504350989098181700975797839010905058838357979797839883035883439223a38d8d9393524d9263a34d638d00531312928d63520d538d8d4d93528d92a3928d53932457486488888864a49397a497175753001393649788a4935348578808888848979788539354558c94814c419495418181955494151400554c81958c550c818c4c54818c9481818101415d558e9d879d8e1d8e47958795878e159555004e4e4e0e558e5d478787078747875d87879d248e8c64994c8e648e59591999a48e8c644c4e004e4e0e8c0c8c8c4ca48e8c998e8c598c998e8e8e5c96961e8e1c9e5e8e5656168e969e4e4e004e0e5c8e5e969c9e8e5c9c8e56965e968423224462628e8e84a2638ea2638e63a2a34e4e4e000ea38ea244846284a2a20484848444514f4f8f8f8f505250918f51908f505291911211100f009051908f918f5290924f9091908f9c55985c588989891c98959818895815955555895c9595004949490989895c98899858959851935f919f1f89898991915189899f5353139111919151490049490989895f9f895f9153935d9e489d88881e1d899e5e9e89889d8948885d895e889d494900490908888848895d885e9d845784448489898784479787891757875789478997448449494900098707874704848484448b8a8b8a8d4c4b4b4d8a8b8c4d4a8a4d8a4c8a4c8b8a8c0d0c0b0a004b4a8c8a4a8b8d8b8a5494229462624b4b8585858585549494145485948b62a28b8b0b854b00454505a28b458b85928a858a5b859b52851b855b854a8a5285921292928a528a8a850a4a450045054a92455b859c5a5f5c9c1f5a9f1c851a5a859a9c9a859f859a5c9a9c5c5f85859c454500059c5f459a8588864886824686874647464242878287488847828688878286484787080706008282028242614f4f216180808061808f80804a808f8a808a8f8f0f4f8a8a8a0a4a8f4aa18000404040005d965f80961f801d96809f805656169d96805d9d568096965f5d809d9d9d5f8040004040009999858058808080855959191898589885808559988099589985809845454505404000400093939b805b801e809e1b5e5b80938053531393935e809e93535e8093935b9e80404040000083848344814341438441814242834381814183828144848281814484828182420403020100) (by decide +kernel)

-- 38 vertices, Wiener index 1729
set_option maxHeartbeats 4000000 in
theorem witness38 : Witness 38 := ofValid (code := 0x61a149215f1f1e9e9ea19e5e9ea15f9e9f9f619e5e9f9f8989898909495f5ea19e49896189610023a3219ba1a1639b1b5b8545859b9ba18561a1a3635b9b5ba345a18585850545a1636185a424004264828f9d1d9d644282a48f5d8f9d9da48f5d0f8f4fa44f5d828f4f82648282028242498242008920605982a082421959998259996089a09982608989898909499982998249028242252464a500a56565a44164a4a5814192925281125281a4a4928181a465a5a5926481528101415f8ea2229f001f9f93534e8e624e8e5f9f9f1393538e8e0e4e8e935362935f938e9f8e6293a225a587606520006556a0965687a0961647566096a09647608787879665a507878747a596a58725a5905965996500505086461959998659998686461090905090869065a58606864690869086906323a3a38a565000509656908a961696564a968a106390508a8a0a8a4a96904a8a906390a3818190934153935050004c8c8c8141904c8113815310908c500c81538c4c8c90938181810141a424648e644e8e9a9a4c001a8c4e8e5a4c8c8ca49a8c8e0e4e0c8c8c8c4c8c5a649a8e5a8c9a865b42429b825646569b1b00829b9616965686864686825b9b5b8696829b86068646820282425e98a2229e62951e9e95959e001858951555a2959e5e9558985598986295555e5895a26298a299458559854e8e5985974e8e1900179759578597978e8e0e4e8e57459985858505458e99578581818b98419894989441989458180054541481544b814b588b810b8b8b4b8b8b5881818101415f9a5d9a945f1f9a1d9d5a1a9494540054149d54945d9d9a9d94945d9f9d5f5a9d9a945a949a878c875994874759944c4c8c1959545400148c54948c478c870c878c8c4c0787874794998c879292969552965695569595565557171615009212529695979255579692955592979552965792a08a8a60912060914a1c9c91a08a918a9c910051115c91609c5c510a8a4aa0514a8a91a05c9c6161a183219194919491a1919494545454145100118383834394519143839451a1830383614386928b935253934693538646868b4b869252131200864b938b8b0b538b4b8606864652868b865e9d5d9e9c8d9d1e1d1c8d9d5e8d9c5d9c9d5c8d9c004d4d0d5c8d5d8d9c8d5e9d9e4d9d5c8d876323a3a387478d638d8da3878b4b8747878b8b4b4d004d0d870b8b8b4b078787474d638b87a05b8d609b20608d8d8d1b5b5818589b9898608da04d4d000d5b8d988d9b8d9b58984d9b988d838e4f83834e8e5050504e8e8e4e8e908f838e4383100f0e008e4f9043834f908e8303838343885b9b889b9b9595881c1b5b5595889515555c95885c885b9b0048484808559b8895889b5c9c888f4f8891918f91888888919757179788575151118f0f8f4f48004848084f51888f888f579788455d888553939d1d53859d8545855d889d1393535d88859d484800480885850545889d938525a5a22265626565888888a262a288a58883884383838383434848480008a5a5888303628343498a8a49898989894a4c4c8c898a4b8a4c8b4a894b8a4b8c890c0b0a09008b8b4a8a49898b895f844f959f5f1f848f95958455848f5f15559f95848f0f8f4f554f849f8f00444404848484445e849a9a9191841e9a915a1a5e84915a84915151115e849a9e9a51849e9144004404845a8444a4246498648a84844a8a64845818588a84984aa4848a8458988a8a0a8a4a4444000484848444864580808087474685808546854580864787858046864785808786458085070605004040400049928049528989898d808d80898d809292529212524d4d4d0d89898909498080804000404000a263232280629a9a63805a1a62a2805aa29aa2809aa3639a809aa3a362a2805a80404000400061618080219ca19c9c1c9c809757179797575c61975c9797805c579c809780808040404000008181424241828484824182428281418284818143838182834381818443834444440403020100) (by decide +kernel)

-- 39 vertices, Wiener index 1833
set_option maxHeartbeats 4000000 in
theorem witness39 : Witness 39 := ofValid (code := 0x5f91915890901f51989890905118989f58915f9111109090505f91505891989f5150909091905f004f569a568f1f968f5a961a8f9f96168f5a5f969f8f0f8f965f9a5a9f564f9f964f9f968f8f994f009da099208f991d995d8f1999608f5d609d59598f0f8f60995d9d59a04f99994f9d998f8f9e569b004e569e961e5b8e1b969e8e8e16965e5b8e5e8e8e0e965e9b5b9e569e4e964e9e968e8e589c974e009857978e981c8e5c9818178e5897575c988e8e0e97985c9c5857984e974e9c978e8e8d568d5692004d96965552959252558d16158d9212924d95920d8d8d8d92565552968d4d96928d8d942494574d009754649497546497178d8d14578d944d64970d8d8d8da4575497978d4d97948d2625a58c93a593004c93a553658c665365a68c1393666665938c0c8c934c93a553a6a54c8c938c518c9123a3a3544c00a3946354518c946394148c91119194638c0c8c944c9154a351a34c8c918c95a4245b8b55649b9b004b1b8b64559b9515955b8b8b9b649b8b8b0b5b958b559b4ba44b9b8b8ba25a8ba222529a9a9a4b008b1a526262928b5a92128b9a9a628b8b0b5a928b9a524ba24b9a8b8b8a8a5d23939d9353631d8a004a9d9d53635d8a1393a34a9d638a935d0a8a8a9d539d8a9d4a938a8a25948a5c9c5465548a1c4a009c9c946594148a5c944a659c8a945c0a8a8a549c9c8a9c4a948a51a4249189526489516452a4920049a4928991921211916492924991890989a45251a48949918926a689a22255a26689556295a2490062951595a2896666956295499589098955a2a6a2894995899388608822882053a0936253a0a0620048a260139388a0a062609388888808a05348a2a0488888a525a5238821886563a1a16365a1a1480061a3886188a1656361a388888808a1a148a3a148888858875d9d58218798871d985d879818986100479d619898479861985d9d58a1078787879d9847879e5a605e9a87209a1e875a9a1a9e87609a4700a09a5e9a479e605e9a5a9ea0078787879e9a47875f5f975b5786571f9b5b861b9b869717979b9700469f9b9f46975f9b5b9f57860686869f974686999c59865c21998699991c865c19998661619c460059a1994661995c9c59a1860686869c99468626a6595ea69999661e85859e9e19668585a65ea6590066999ea65e45a65945858505a68585458526848484844d4d66a68a8a4a4aa6668d8d8d8a8a8d660044440d8d8d0a8a8a8484a6044d4a844484252484848764658764a5a4656487a4654747a5a4a444004484a5a484a4a50784870484844744848484232286a28663a36263a286626263a2a34646a344440084a3a284a2a2840686048484464450a160a1a02120838383839090a09060616160a061901090900043435083a0a0a18350038383435f5f895e8983831f1e83839e9e49499f9e895e5f895e839f9e4300438909899e9f838303498343859c5d9d5c838383831d1c5d5c859c85855d9c9d5c45839d9c4343009c83458585058303834543505a9b5b9a9090909a5b5a1b1a828282829b5a5b9a9010909050829a0042429a9b825082028242588c598c5898994c4c9898828219188282588c8c59598299988c0c8c420042989982824c028242855697565756579685858582828282171696975796458296969682454242008585058282024542954f4f949555548f54559495548f55948f15148181818f0f819494819495810041414f818101419393924e4e5293538e93525392528e538e81811312818e810e9293819392814100414e8181014151888b8888888891514b4b8b8b5191484881818181119181818b8b0b888808414100814b480141504f4f4e4e908f8f8e8f8e8e8f8f8e8e8e8f8f8e8e90100f0e5080805080804f4e8000404040008c8c8b8c8b4d4d4c4c4b4b8b8b8c8c8d8d8b8c8c8b8b4d80800d0c0b804c8080804b40004040008988898888888889898a8a4a4a49494848898a8889884a80808049800a09088080484040004000858787868686878685858586878587858547474646458047468080458080450706054040400000848484848483838383838382828282828281818181814444444343434242424141410403020100) (by decide +kernel)

-- 40 vertices, Wiener index 1940
set_option maxHeartbeats 4000000 in
theorem witness40 : Witness 40 := ofValid (code := 0x2654948c22a26266629466a6a294a6a294941494548c8c8c4c8c0c8c4c94624c668c8ca28c549427009f5f9c67869c1f9f461c5c5f9c5c869c86679ca79c5f869f46679c8686868606469f5c9f869c54940024a4946499648994995999198959949414945449a4998999944989098989894964895954949f5f250061a121611f9f619f845f65a1a19f9f654484a55fa19f848484446584a19fa504848484448798a16100a1216195956158985587189558159595559598a187554758878787078747a1984798872767a7a0a0006020881e9ea0885ea09e60889e674888a0485e88a0675e9e880888884888609ea7a0a09d642423600020649d1da09da3a063609d639da4a3a0a45d9d9da3a3a4a4a0635d9d6460a35d9d6283976161222100a162614383a25783175797a2a2834397a18357a2a2978362a197a28303838343662664249a9064a4005aa466a61a9a9090505aa4909a901090509a909aa4a4509a669064a65a909a629a8b9a8b228f625a004f8b4f1a8f4ba28b5aa28f9a8b8f0f4f8b8b0b4b4b629a8f8b8ba25a8f9a81468161618f2161864f00864f8f8f81814186418f818f810f4f468f8f868686860646818181014166269ba65883834366989b001ba65b18835898a65b8343985b83a6a65898839b9866a683038383439c5c59939c8f8f999c4f4f1c008f195c5999939313538f8f0f4f998f8f939953998f93535c598f939e5f825f555e959e1f1e9e9f82004295829f15959555955f5e9e55825e959e9e4295828282028242a59b25658297975782829b5b1b420097175782655b9ba5975b9b5782a597659b42978282820282429c5c8ba3238b6396964b961c5c8b9600561663969ca38b568b968b8b0b4b4b96639c8b8b5ca35696a08d59998d60602096a08d96598d195600164d96998da05699960d8d8d4d9996994d8d8d6059569681908190589081575098415897905718170097419081901081505790589798509881908181810141928d929a239a638d5a5a8da3921a8d634d8d00525212529a9a920d8d8d4d9292634d8d8d925a929a27672565926781a7a5a741a792926581814152005212528181929267a5a76592a781a58181810141889b84449248848884889b5b1b925b9b9b885252001252485b888484844488088888480484848444549454935593959195959491535593959594151413001191915155919193515395959153519554918e834989928383438e898e4383928983838e52525212004e4e0e924e498909898989498303838343885f9f5f96489f881f888e96885f965656169f9648884e004e0e964e968e8808888848888e9f56968e9b9b9d9d5e5d9d8e1e1d5b1b5e5b9b9b8e9e9d5b8e4e4e000e9d4e5e8e8e8e8e5d9d9b8e9b5d9d4c8c91908c8c8f91504f4f8f4f8f8f909050918c8f5111100f008c0c8c4c51504c8f8c8c518c8f918646978a55978657868a46869755578a175715958a559597868a004a4a0a86868606464a9795868a2767a78a476787a78e8a8ea78e8787878a8e87678a8e4e4e4e0e4a004a0a87870787474a8e47a7878a984989585e989e9e1e9e58985e89188a588a898a8949985e894a4a000a09898989494a899e988a4c8c84448b8b848d844b8d8b848b8d4b4d8b4d8c44848b8c8b4c0d0c0b004b844c4d8b0484848444a58525658585a591a54b858ba58b654ba58b9165855111858b5185850b4b00454545058b5185a591628585908522a26250628593539093909050939313538510905085858593450045450553a28590934c8582a3238563a3828285a38242426382a3638c85a385858c4c850c854c454500450582820282426626859d85855d8d669d1d669d8d8da64d8d4d9d858d85855d9d0d85854d45454500058da6855d9d864649894748868886884686888787878688868948884948868746474986090807060088894786878aa46424a4936480648a80805380808a8a808a8013538093938a4a4a4a0a8a53808a9300404040009c5c91809c6060209ca0801c5c80805c60809180805111919151a091918051a0809c914000404000879a5980479a87805a5a8080591a198759805a80809a809a998799479a80878707874740400040005494548096945d80969d1d809d80805656169414805480565d96969496809496805d9d404040000081838144828381438282414382424281814182414481438181838482844483844281820403020100) (by decide +kernel)

-- 41 vertices, Wiener index 2050
set_option maxHeartbeats 4000000 in
theorem witness41 : Witness 41 := ofValid (code := 0x89549749899421619489575494578997176194149457548949948997a189098997944994976189a1a40055a42464a4935393959387475587958787159313475364a487a45355a464930787879587a447875455009e955e44949e941e845494559e9594951514949e54845e949e84559e9444959484045e84844496a3a30063235d5696a3631d96568686465d169686869d469da386a35d5663a3968606869da38646864927a36300235089a7a3639090a7a7899089a3678967a7a710499050a7a763098967a34990a3508990a4645e252400a4a58a4a1e658aa58a9ea5a5659e9ea49ea5645e8a4aa5a50a648aa4654a9e5ea48a9e9c90445d509000909c5c841d1c5c9c9c905d9c845c9d9d9c109090505d849090449c9d84048450844428a0a856829682002060a09696568282426816966860a0a042a89682a056a068969682a88260028242615383a193839f21001f43935f9f5f939f83619393134353a183839f53a15fa19383939f83036183439a9a9a8a8a4a5c6020008a9a1c5c1a9a5a5a9c5a5c609a9c8a8a8a4aa09a0a8a8a9c9a4a9c609a8aa08fa326636323a683438300a3a68fa64f8f83a366668343a68f0f834f8fa6634fa683a38f6603838343578ca225a26522978c97a500628c574c8c176597974c578c628c97a20c8ca5974c97658c6297a2a5a2549b549ba29f22945f1f9462001b5f5b9b945b9414949b54629b949f9b9b5f94a25b949f629fa29ba296479c5687965c56965c99961c009919598716875c87479c9c59879959569c99960787879c8796478757555597959f97975f1f95575f98005818179515959557989898959f97555f979595589f95975898988f8c8f8c8f8f8c988c984f4c5b1b5800188c5b989b4c9b8c8f0f8f4f0c8c8f4f4c5b588c8c8f589898829a9a4682868242825a998699591a19005a825a86869a4642598682599a9a9999860686828202464228929a5da89d5d68925a921d9a921a9a5a009d5a689d12929da852925d929a689d529aa89d529a9292618b8b25a5659b21619ba5655b1b8b5b9ba1004b9ba18b8ba19b4b8b8b0ba5a14b5b658b8ba1619ba19a27268b67a6a68b9a5a669a9a8b1a9a5a5a4b0066678b8ba7a64b8b8b0b9aa74b679a8b66a69aa7a628912691a8a65c68915c669c1c5c9c9c91689c66005191119ca6519191919c68a69c51a866a6a891a69127918c67a78c602060a04c918ca04c8c8ca06751009111a78c51910c8ca0a74c67518c8c60a091a057478397878397834383435787475787971787878e83004e8e830e4e974e8e978e078787830383474354535446938694935393948654948686468e868e14134e008e8e0e4e534e8e948e860686948e8646868264a2a224642242828d8d6262a2828242a282a4a2a48d8d004d4d0da28d4d64a2a4828d628202824249895e9e495e8d899e8d1e99995999195989999e89998d8d4d004d0d598d4d09899999499e5e8d899e918b8b8b8d8d8d8b918d8d92918b8b8d91524b4b515112114d4d000d8b0b4d8d4b52518b8b528d91928f908f8a504a50908a4a4f908a8f8a4f8f8e8e8e8e8e4e4e100f0e008f4e0a4f8a8e8e4a908e508a909d53885d939d5d935393991d99599919595d888893139d539d5988990048888808939348489399888896555556959688569695958896565588958e16158e884e4e8e8e0e4e48008888088e8e48488e96888885a3a36363238d9f5f1f63a35f9f5f8d9f9fa39f9f9f8d8d4d4d4d0d8585004545858505859f8d458528648fa42464a468a8854fa8a88fa84f8f68a8a468a4a8a8640f8f4f8585450045858505858fa44585858b448b8585448b8c85844c848b8b4c8c8c4b4b844c8b8b84854b850c0b45450085850504848445449227a78167a79b9b929b92925b1b925b81525b679b671281a79b52929b92818181004141815281014191819125a565a5989198a565918158581898659851518111989851919191818181410041818158014149818881494a88898a4a89888a818a8881898888898881818949884a48480a09084141004881810141a6a626a2a2a6228080a2666262a2a68880a28866668880a662a688a24848888808808048004040400092925e9e9e5e806020601e92a092929e8052a09e9e601292805e5292a0929e9e8052808040004040006190809850905021619880909098585818986198a1a180981090905098a1909080805880404000400085478046858580808085808687478686468786878686474680858685858545454507060540404000008281448182834442438343848481828242838284848343814283838284848181444141410403020100) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem interval {n : Nat} (h : 5 ≤ n) (u : n ≤ 41) : Witness n := by
  by_cases hn23 : n ≤ 23
  · by_cases hn14 : n ≤ 14
    · by_cases hn9 : n ≤ 9
      · by_cases hn7 : n ≤ 7
        · by_cases hn6 : n ≤ 6
          · by_cases hn5 : n ≤ 5
            · have eq : n = 5 := by omega
              subst n
              exact witness5
            · have eq : n = 6 := by omega
              subst n
              exact witness6
          · have eq : n = 7 := by omega
            subst n
            exact witness7
        · by_cases hn8 : n ≤ 8
          · have eq : n = 8 := by omega
            subst n
            exact witness8
          · have eq : n = 9 := by omega
            subst n
            exact witness9
      · by_cases hn12 : n ≤ 12
        · by_cases hn11 : n ≤ 11
          · by_cases hn10 : n ≤ 10
            · have eq : n = 10 := by omega
              subst n
              exact witness10
            · have eq : n = 11 := by omega
              subst n
              exact witness11
          · have eq : n = 12 := by omega
            subst n
            exact witness12
        · by_cases hn13 : n ≤ 13
          · have eq : n = 13 := by omega
            subst n
            exact witness13
          · have eq : n = 14 := by omega
            subst n
            exact witness14
    · by_cases hn19 : n ≤ 19
      · by_cases hn17 : n ≤ 17
        · by_cases hn16 : n ≤ 16
          · by_cases hn15 : n ≤ 15
            · have eq : n = 15 := by omega
              subst n
              exact witness15
            · have eq : n = 16 := by omega
              subst n
              exact witness16
          · have eq : n = 17 := by omega
            subst n
            exact witness17
        · by_cases hn18 : n ≤ 18
          · have eq : n = 18 := by omega
            subst n
            exact witness18
          · have eq : n = 19 := by omega
            subst n
            exact witness19
      · by_cases hn21 : n ≤ 21
        · by_cases hn20 : n ≤ 20
          · have eq : n = 20 := by omega
            subst n
            exact witness20
          · have eq : n = 21 := by omega
            subst n
            exact witness21
        · by_cases hn22 : n ≤ 22
          · have eq : n = 22 := by omega
            subst n
            exact witness22
          · have eq : n = 23 := by omega
            subst n
            exact witness23
  · by_cases hn32 : n ≤ 32
    · by_cases hn28 : n ≤ 28
      · by_cases hn26 : n ≤ 26
        · by_cases hn25 : n ≤ 25
          · by_cases hn24 : n ≤ 24
            · have eq : n = 24 := by omega
              subst n
              exact witness24
            · have eq : n = 25 := by omega
              subst n
              exact witness25
          · have eq : n = 26 := by omega
            subst n
            exact witness26
        · by_cases hn27 : n ≤ 27
          · have eq : n = 27 := by omega
            subst n
            exact witness27
          · have eq : n = 28 := by omega
            subst n
            exact witness28
      · by_cases hn30 : n ≤ 30
        · by_cases hn29 : n ≤ 29
          · have eq : n = 29 := by omega
            subst n
            exact witness29
          · have eq : n = 30 := by omega
            subst n
            exact witness30
        · by_cases hn31 : n ≤ 31
          · have eq : n = 31 := by omega
            subst n
            exact witness31
          · have eq : n = 32 := by omega
            subst n
            exact witness32
    · by_cases hn37 : n ≤ 37
      · by_cases hn35 : n ≤ 35
        · by_cases hn34 : n ≤ 34
          · by_cases hn33 : n ≤ 33
            · have eq : n = 33 := by omega
              subst n
              exact witness33
            · have eq : n = 34 := by omega
              subst n
              exact witness34
          · have eq : n = 35 := by omega
            subst n
            exact witness35
        · by_cases hn36 : n ≤ 36
          · have eq : n = 36 := by omega
            subst n
            exact witness36
          · have eq : n = 37 := by omega
            subst n
            exact witness37
      · by_cases hn39 : n ≤ 39
        · by_cases hn38 : n ≤ 38
          · have eq : n = 38 := by omega
            subst n
            exact witness38
          · have eq : n = 39 := by omega
            subst n
            exact witness39
        · by_cases hn40 : n ≤ 40
          · have eq : n = 40 := by omega
            subst n
            exact witness40
          · have eq : n = 41 := by omega
            subst n
            exact witness41

end Carbon

-- Middle

namespace Carbon

-- 42 vertices, verified total distance at most 4334.
set_option maxHeartbeats 8000000 in
theorem witness42 : Below 42 (bnd 42 + 4 + 4*42 - 144) :=
  ofBound (code := 0x84858487868685848784878685868584874746454485848786868584874544474607060504454447468000828180834043424183828180818083828180838282818083404342418382818041404342030201008ba1008ba1a1619b215b9b8b1d4b1ba19d61a15b8b9b5b9d5da18b9da15d0b9d4b5d8b9d4ba18b619da18aa0a0008aa05a609a204a9a8a1c601aa09c9aa05a8aa05a9c5c5c8a9ca05c0a9c4aa08a9c4aa08a609c89a3a3a30089235963991f4999899f6319a38999a3595fa3599fa35f899f495f099f49a3899f9fa3896388a288a2a20098225862881e4898a29e6218588898a29e5ea2589ea25e889e485e089e48a288629ea2888040615a25a100a5219a65a5a180a11a6561a1805aa5a55aa5a140a5a19aa1a56580a5409aa1806180008343a06059249900a4208364a4a060a01964a4a08359a0a459a49943a4a083a0a464a0a4439903836083824227a36358239800a7a38267a76763a31858a7a382a7a3a758a39842a76782a3a798a3a7428202826381415b26a262a6229b00a6a281661b6662a2815ba6a25ba6a2a6a6a29b41a66681a2419ba2a6628101818a8e934a258a65a5a59300938e8e5393658e939353a5138ea54e930e534ea50a654aa58a934a4e938ea5898d899249249264a4a48d00928d8d529264a49292524d128da44d920d5249a4096449a48992a44d928d888c27889148a79167a78c8c0091678c519151a79191a74c118c514c910c6748a7089148a7888ca74c918b8f4b268b90a6a69066908f8f0090668f509050a6908fa64f100f504f900b664ba68b904ba6908fa64f96a0276093a0a7606720539367a000a0a096931653561396a756939653a067a0a796a056a796a0a7609695a3a326639223a66366a35292669500a3a355921552551295a6a39295529566a3a695a355a695a3a66394a291a225626522a56265a25191a29400a251549114a554119451a29194a59465a2a594a2546294a2a597a16190a124616421a49064a150a1a197001750579097a457109750a190a1a4976457a497a1a46197a147879895875898985887958751989555511800981591559511585198958787c74798078755879598479146865b9b9486869b9b5b9b9486501b94545090009b145b54941086509b949b86c6468606865490949b464585855a9a975a859a9a539a9785531a97571793009a135a57979785539a459a85c5578505854593979a448496845999995984998452999656521996991692009612595699968452c44499848456840499449296958d5b9f5f8d9f9b8d5b1f4d9b8d1b559f95555b159b0095959f4d5f0d9f955f9f9f959b559f9f4d9b8d948c8c5a9e5e5a9e9a8c8c1e4c9a941a549e9a545a149e0094949e4c5e0c9e945e9e9e949a548c9e4c9a978f5d8f599d8f599d99998f1d4f9d97195717995759979d00970f9d4f5d9d9d975d579d9799998f9d4f968e9c5c8e58988e589c4e988e1c569c96185816985696969c005c0e9c4e5c9c9c9698569c964e988e9c8040915c918d40918d9c8d4d511c8d80519151808d914d8d115c009c0d915c9c8d9191409c8d804d800083438c905f909f43908c1f8c4c50908c83509050838c5f4c8c1090009f0c905f9f8c8c90439f03834c838242938f935e8f9e4293531e8f4f53938f828f935382135e4f8f0f93009e8f935e9e9e8f93428202824f81415d928e92928e9d414e521d8e8152928e818e92528e125d4e9d0e92009d8e925d419d8e924e8101814585275c4989a78567a78949671c679c89a789a745e7a789a75c5c9c89a7009c09a74985058545a7899c448488265f48a6a684661f884866a6669f88e688a6445fa688a6a65f9f88a6009f08844884049f44a68847874b8b255e65a5a587651e8b4b8ba5659e47e58ba5a55ea58b8ba55e9e0ba5009e07874b878b9e47a546865d4a8a248664a4a44a641d8a9d8aa464a446e48a8aa45da49d8aa45d9d0aa4008606864aa48a9d4629418981499789819741894997898197975717a957a9978957979781894149a909a900696969a9a901a9294096888048408880968888489656809696a916a9569696885640968088a948a90869006969a9a9a90029434b958b8395438b83958b8b4b9555839555a915a95595958b8b4395830ba94ba96969006903a9a9a92942824a948a8294428a4a948a8a94945482a954a9148a549494828a4294a90aa94a69696900a902a9a9452885a28e62a822a8624ea28e8ea285628e858e45a28e8ea24ea80ea84e458e85a2a8a805a80068686844286184a18d61a821a88d4da18d8da18461a1848d444d8d8da14da80da8a1448d84a8a8a8046800686847288c6087a0a860a8208c8c4ca0608ca08747a0878ca04c8c8ca84ca80c87a0478c07a8a8a8686800684628a38f638623a863a8a38f8f4f86638fa38f46a3868fa34f8f0fa84fa88f86a346a806a8a868686800) (by decide +kernel)

-- 43 vertices, verified total distance at most 4594.
set_option maxHeartbeats 8000000 in
theorem witness43 : Below 43 (bnd 43 + 4 + 4*43 - 144) :=
  ofBound (code := 0x88c889888b8a8b8a89884b4a49484a49484b8b8a8988888988898a89888b0b0a090849484b4a8a89888b8400c447464544848786858584858484878685868584874645444785848786454447460706050487868584c0c0004342414041404342818083824342414082818083838281808382818080838281838281800302010087474300c325c38387439487a5835443878394946594148394944754a5a554a58347940787658703836583864642c200c224978286425786a4829742868217976497468297975757a4a497a48246860686648202826485454127c100c141968185815685a7819641859616966796458196a75656a74596a7816785058567810181844440c026c00084409580a6805584848095406695159595954480a6a65555804495a684668404806680009f9141a19f4191009f21911fa16151a191419f5f91a19161a1115f9f519fa15f91a1919fa19f51618101819e904090a09e4090009e20501ea0609ea09040905e90a05e60a010a09e509e905e90a0509ea09e806080009d93434393a39d2393009d63531da3439da393a3935d93135d63a39da39d53a3935d939d539da3038363839c92429c4292a29c229200a262521c92429ca292a2925ca2125c62529ca29c92a2925ca29c529c820282624b90a39057a397235063900090a3a39797904b17979097a39763105757508b0b8b908b50974ba3a39763904a93a2969356a293225362a20093a24a9696939616969313a296628a5656538a0a8a93a253964a93a296624992a1a195925561922152a1a1009292499595929515956112a195528955559289098949a152956192a1954891a054a094915160912091a0a0009491489494919414946011a054518854889188089448a051946091a04a8a43438f838a838a438f8f4a838f00ca19ca4f8a994f8a4f8a990f8f598f8a0a8a5983998f4a0383598349894289428e828e8289428e8e4982c900c9184e4e899898894e898e0e8e58588909894982988e820282584888418188418d418d8188818d8d481bc800c89b4d4d88889b884d5b8d0d8d885b88088d48819b5b8101814b8b408c808b408b408c804b808c8ccb1acb008b9a4c4c4c8b9a8b8c5a8c0c0b8b5a8b9a8c4b80805a80009fa6a68f268e665f9f9fa61f8e8f8e4f4e8f9f004ea64fa64f4e5f0f0e9f8f5f8f8ea69f669fa68f669fa69ea5a5658e258da55e9e9e8d1e8d8e9e4e4d8e4e004da55ea54e4d8e0e0d9ea55e8e8da59e659ea58e659e9da4a48c648d249da45d9d8d8c1d8c8d9d4d4ca44d004c4c5da44d9d8d0d0c8ca45d8d9da49d649da48d649ca7a7278f678c9c9ca75c8f8c8f1c4f8c9c4c4fa74c004c4f5ca70f9c8c0c8c8fa75c679ca79c679ca78c8646a1a1469e86615e219ea11e6186a18c864c865e4c4c00a1a19e8c9e8c0c8c5ea146860686866186a18c8545a085a0459d9d605d2085a01d604fa08f854f855d4f9d00a0a00f8f9d8f458f5da0858505858f6085a08444a39c84a344239c635c6384a31c844ea38e4e4e845ca39c00a38e0e8e9ca3448e5c84848404a38e63848747a2479f87a25f229f621f6287a28d874da25f4d4d87a2a29f009f8d0d8d5fa2478d0787878787a28d629b929b5457949797929b52579b52541b975b94179794149412979700579b54975b92949497529b5b979bd79a919a965756975196919a57569a51971a965a17169697969711965700569a97965a919a979651d65a969a99909996955655995095905056559959961995961615959595961099560055909695595099969599d559959893985495945593985394985355549458951894951514139494955498550058939594945398959498d4582a4598859f45985f989f851faaaaaaaa58aa185f85989898459f5f85989f58006a6a6aaaaa05aaea9885582a449b9b849e44845e9b9eaa1eaaaa1baa5baa9b5e849b5e9b449e5b849b9e6a006a6aaaaaaa045bea9b842a479a479a879d9d875d9aaaaa1daaaa1aaa5a9a9a5d879d5d9a479d5a879a6a6a006a07aaaaaa875aea9a2a46999c469986999c865caaaaaa1c59aa19aa8699995c469c5c99999c59866a6a6a00aa06aaaa998659ea4929a727a967a990508990509049a7a749908990908967a9a9a910a78950a7a9a909a9006969696789a7904829a6a926a96693935388a653934888a648936693938813a9a9a9a6a68853a9a9a90869006969936688a64b29a565a925a98b9292524ba55292928ba54b8b659292a912a9a952a5a58b0ba9a9a969690069a592658b4a29a4a964a924518a9191914aa4514a918aa4918a6491a9a911a98a51a4a4a90aa9a9696969008aa491649ba72827a867a861a821a8a19b61a71ba85ba89ba7a167619ba1a75be89ba7e85ba79b67a1a79b006868689aa628a826a866a860a820a6a09a60a81aa85a669aa6a0a6609aa0a65ae89a9ae85aa69a66a0a66800686899a52865a825a823a863a863a5a39959a819a8a36599a5a3a5639999a559e8a599e859a59965a36868006898a428a864a824a822a8629862a4a2a858a818a4a2649898a2a462e898a45858a498e8a2a4986468686800) (by decide +kernel)

-- 44 vertices, verified total distance at most 4820.
set_option maxHeartbeats 8000000 in
theorem witness44 : Below 44 (bnd 44 + 4 + 4*44 - 144) :=
  ofBound (code := 0x59845a92929a99999a999a92929a999a1a1999845a59849a129944845252849a994444845284045984845a59005887989191999998999898919199989919188787595847991198878751514799984707875187595887878658005b989b90909b989b98989b90901b9b98185b8686589b469810508686504646989b8606865086585b865a855b00939b9a939b9a9b9a939b9a931b1a9a9b5b5a8585139a459b535385859a45459b5385058585855b5a8e82828e00a12582654221a54e8261a1a1a5a142a582618e4e4ea5a58e0e8e65a5a142a18e8e8282a50261658d8d81818100a024a4644120a04d816041a0a4a08da48160a44d4da4648d0d8da0a4a041818d8d8164a40160808c8c80278000a323a7674063a34c80a340a3a7638ca780a7a74c4c8c678c0c40a3a7a380808c8c6367a70083838f8fa22683004322a6668362a24fa6a243a283628fa64fa6a64f0f8f668fa243a2a68f83838f036266a683839797658325430083a5a51f575f9757a5439f179f835f9f9fa5a5835f9765a5439f579783839703a597659682829642648224a40082a4961e565e9e56a4425e169e82a49e9ea464825e9656a4429e969682826402a4969595818127416781a7a700815d951d55419d55a7815d159da7a79d9d9567815d9d55a74181959581956701a7809494808026406680a6a600545c941ca6409c549c805c149ca6a69c5c946680409c54a680809494a69466008e94948e4e9463a3239d5d5400a31d94a39da354635d9d144e4e9d9d8e0e8e5d9da354a38e8e949463949d948d8d9797a24d976257229c5c9700a21c57a29ca217625c9c9c4d4d9c5c8d0d8da29ca257978d8d979762979c968c8c9661a14c965f56219f1f9600a1a156a19f9f16615f9f9f4c4c8c5f8c0c56a19fa196968c8c9f96619695958f8f9560a04f9e5e5520a01e95009ea055a05e9e15604f9e9e4f0f8f5e8fa055a09e8f95958f959e9560a8a929288141978157974181975781970068c16917a881a968a9a869a8a881a9a9a8a8418169688197a901a82baba82880804096805696409696568068006bc0a816ab80686ba8aba8abab8040a8abab8080686bab96a8002b2aaaab958383434383559583959555c36b006a83ab15aaaa6b6aab83abaaaaaa43abaa6a83836b03aa95abaa2a29a942948282944282545482949469c26a00a982aa14aaa96a69a982aaa9a9a942aa6a698282aa02a99488885b5ba38863a3235e889e631ea35e1b9ba39b009e9ea3889e9e889ea35ea388a38808489b9b48639e48a35a8b8b5aa2a28b629d225d8b5d621da29a1a9aa2a2009d9d8b8b9d9da29da25d0b8ba28b4b4b9a9aa2629d4b59598a8a61a1a18a8a9c215ca15c611ca19919999ca1009c9c8a8a9c5ca19ca18a0a8aa1994a4a994aa1619c895858898960a0a05f899f201fa05f6098a098189f9fa0009f9f8989a05fa09fa0890989989849499f49a0608e478f284e8f8e4f8e8f8e8f4e8f8e4f68688787a8a88f8e004ea84f0f0e8e8f47a8a847078e688f8f8ea8a82b8d468e4e4d8e8d8e8d8e8d4e4d8e8d866b6b868dabab8e4e004dab8e0e0d8d4646abab8e068d6bab8e8dab8d2a8c458c4d4c8d8c8d8c8d8c4d4c8d85856a6a8d8caaaaaa4d004c8c8d0d0caa4545aa6a8d058caaaa8d8c448c298f8c8f4c4f8c8f8c8f8c8f4c4f69848469a98c8fa94fa94c000f8f8c0ca9a944448f698c048fa9a98c9093505393649024a4649c5c935c901c90939c909ca45c9c1393901000539c50939c90905390935064a4a49c52939253279267935fa7679f1f925f939393929f9f9fa75f131292935300529f93929f93535293929f67a7a752519291922691669e5ea666921e915e9e9292915e9e9ea6921211919e5200519292919e91525192a69e66a69051509165912590659d5da55d911d90909d9191a55d9d9d90911110509d51009d91919091905150a5a59d6596474696808040968056964096965680865687868716868047468786878686960046d64707068687869687009595464595838343438355958395955585855586838615858546458695868585460045d586060585038595864494944542948282944282545482949485848454848285148584454484948584d44500448485050485028494444797978141978157974181975781975784878717878184478487448787978447d744000787840497840187aa2aaa5393888b93888b888b93888b9393936a6a484baaaa13936a935353aaaa0b8b8808004b9348aaaa484b52a929a992928b8a8a8b8a8b92928b8a69929269a94b4aa992129269a95252a90b0a8a8b4b004a924aa9a94ba851a8288991918a8a898a898991918a68689191a8a84a4968911191a8a851518a0a0989914a00494a49a8a82bab50ab898890908889888989889090906b6b9048abab49906b901050abab508889090848904900ab4948ab59598a8aa364632423648aa463a4a38aa399199963a44aa3a48a8aa464a3a4a38a0a8aa3994a4a9900a4a4a38958588927a26762a72267898962a7a298a29818a262a749a7a78989a267a2a7a289098998984949a200a7a788885b5b6126a16688a62166a18861a61b9ba19b48a161a688a6a688a6a166a188a18808489b9b48a6a100a65a8b8b5a656025a0658ba520a5a08b609a1a9aa0a54ba0608b8ba5a5a0a5a0650b8ba08b4b4b9a9aa5a5a000) (by decide +kernel)

-- 45 vertices, verified total distance at most 5088.
set_option maxHeartbeats 8000000 in
theorem witness45 : Below 45 (bnd 45 + 4 + 4*45 - 144) :=
  ofBound (code := 0x8ba4a487814b81248b874741814781418781a481874b47878187648b41878b640b87648b07814ba4818701a4a6008a80a686264a80468a864640808680408080a646864a86868040668a66868a660a86808a06804aa6a6860089a5008882a5822549884889824842428882a58282494888828888894265896588886509088289a5824902a58891918d009891984d5198228da2919891588da251184da26258628d11588da20d918d8d8d62a28d4d98989898518c909090009a509a4c8c9a219aa1908c905a1aa150614ca18c5a618c105a90a10c8c8c8c8c61a19a4c9a509a9a8f8e8f998f004e4f99238e998f99a3598e8f4f19a3a3634e638e59598e0f0e8fa38e8e8ea38e6399994e994f994b2b9090504e00ab8b8b8e90abab90908e8b908e50ab4b4e908e8bab108e0e8b8b0b6b8e8b8b6b4bab4e508b6b8f4a2a4d8f4f8a00aa8f8a8d8faaaa8a8f8d4f8f8d4daa4a8a8f8d8daa0f8a0d8a8d0a6a6a8a8a4d4aaa6a4f8a2c9149514c91ac89008c9189ac91ac8c89918c5191494cac8c8991118cac89890c6c8c09896c89ac4c49896c5196469694962786a796009686469654869494a767544616a71486a7a794676786565686865694069654a79486869595482993959588a988009553489593889353a969a94815a9138869a993556988885588085593a99553889388479797972892a897879787009752479292876852a817a84787a8129268a887576887875792075752a89787879241469d93938186818146538600819d1d4193535d8146869386139d9d9d4193869d818686938106c15d535d01869c40488092928088808848529c0080921c4080525c9248889c8812409c9c9c928888808808928052c05c885c00479b42948294828287548747829b0042941b5b8254879447149b879b429b879b948787828207945b54c202875ba0844299825982828484a09920994200a082a01982a0848444605959429999c244c244828282609904a0026099419f8358988183818198839f411f9881009f819f18839f8358435f9858414398c181c1435f81819f980398015f85409e805a9a8085809e9a859a401e9e80001a809e85859e5e5a45409a5ac0459a4580c0805e80059e9a5e9a008f9b8f93284fa84fa88f5368539b5b938f1b008fa8a8a8939b139b9b680f8f8f689b8f93939b935ba8539b4f5b91919d519227a7a7516791525d529d1d9291a7009192a7a79d9d12119d67679191929d9192929d525da75d9d519c909029509450a9a95469909c5c54901c9490a900a994a9149c9c69109c90699090949c9c9494a9545c505c9c8946494d6186864d49468d2146a1a186898da1a18d0086a186866189a18d890d898d86098961064dc6498986864b8b48884c634b884c23488ca348a38c888b8ca3a3a300886388888c8ba38b8b0c0b8c88088b634b4cc8888b88474a8a62874e4e4a878e2247a2a2478a8e87a28ea287a200876287a28e8a0e8a8a870a8e62078ac74a4e87878a9e849e58846398848423989e84981e44585e9e8418a3638400c4c49858a3a39844a344c4a35e639e04985e989ea0a083625a83839a83a0229a20839a60435a1aa08383a262c300c3a29a5a43a29ac3a24362a2609aa003a0609a859f9f856159858599999f21991f85595f4585199f6185a1c5c50059a1999945a145c5a15f61a105999f999f5f6440a429a45980a924996999994080598040801969a4a4a9a9a95900a999996964a4806480a4808099a499a400a666425828a62682a8989868829842425882688218a8a6a658a8a89800a866986866a6828282a6a682980298a641a565a55a27a72581679a9a41819a81415a1a6781a5a7a5a75aa7a79a0067659a8165a5a581819aa581a5019a95668395a627269583675595838395a743c383678383a615a743a7a7666700c3c36655439555a6a69503a683a68597652997a5852597976957978585c5a9458585691785a5a9a94569a965c500c5456557a5975705a597a5a585648496a4289696842456966884968444c4a8688484a4168444a8a86468a8c4c40056446456a4969604a484a4a42c669685969626856c569685ac8585c5ac458585a68516a696c545ac66ac66455600a6ac566c960596a6a66c85952b659584956b258484559584ab8444c4aba58484a584154495c4abab65556544ab00a595556ba5049584a56b64972a979783836a249783578383aaaa43c383a48317a483c3439764aaaa435764a4aa006a975797a4036a83a4969f2a629696966a9656229fa21faaaa5f9fa29f9faa166296625f9faaaaa2a25656a26a00a29696969f6a9f5f2c959e95619595956c9e5521aca11e9eac5e9ea19e61ac155e9561ac9eac55a1a16c55a19500a19e95955e6c9ea02b979797636b979723a05720aba360a0aba0a0a31763ab636097ababa0a357a3a36b57a3970097a097a0606b4b8b8d4d92924b4d8b8b8d52cb525b92921b5b528d4d4bcb9b9b128d8b8d8b0d8b0b8d8d8b8b8d00cbcb9b8b5b8c4a8a944c948a4a4c548a8c5dca541d94948c5d54ca4c4a149d9d8c8c8a8a8a0c8c0a8c8c8a8aca00ca5d9d8a898e4993934e4e89498e5389535cc9931c93538e5c49c94e9c139c898e8e0e89898e8e09898e89c9c900895c9c9e902a90509d506aaa9eaa905daa1e1d905e905d50aaaa9e5e9d9d9d10aa90aa90909d6a6a5e9d9e5daa009d9e2ca08f9c8f4fac4f6c8fa0ac205cac601c8f4f8f5ca0acac9c609cac9c0f8f8fac6c8f9c9c6c60aca05ca0009c912b9f519b916bab51ab919fab1f5b915f1b5b5191ab9fab9b9b5f11ab9bab91919b6b915f9b6b5bab9f9b9f00) (by decide +kernel)

theorem Middle {n : Nat} (h : 42 ≤ n) (u : n ≤ 45) : Below n (bnd n + 4 + 4*n - 144) := by
  by_cases hn43 : n ≤ 43
  · by_cases hn42 : n ≤ 42
    · have eq : n = 42 := by omega
      subst n
      exact witness42
    · have eq : n = 43 := by omega
      subst n
      exact witness43
  · by_cases hn44 : n ≤ 44
    · have eq : n = 44 := by omega
      subst n
      exact witness44
    · have eq : n = 45 := by omega
      subst n
      exact witness45

end Carbon

-- Large

namespace Carbon

-- 46 vertices, verified total distance at most 5346.
set_option maxHeartbeats 8000000 in
theorem witness46 : Below 46 (bnd 46 + 4 + 4*46 - 76) :=
  ofBound (code := 0x81c1c1c1c1838381814581478381478345874385418181838385858787874385418587878507430541034501478000c0c0c0c080828280824480464480468240864284828080828684848640864284848486864006420446024400c9c900c989c927a749a7a7524997a7974952676789891797529789128957929257576792099289899292a79797a7c8c8c800c888a626a64896a6514851a69648886666889616965156881188569191569166910891888891a6a69696cbcb8bcb00cb4ba525a54b95a5504b50a5958b8b6565509515958b558b10555590900b90659090908b8b95a5a595cacaca8aca00a44aa424534a94a4944a53a4648a8a6494539414138a548a93545493930a93648a93938a9494a4a49a9b2b9a4b9b005a8b5b4babab8b4b8babab1b1a9a9b6b9a8b9b8b6b8b8b9b9a5b5a0b9a6b9b9b9a8b8b5a9b9a5b9a999a2a994a5a00598a8a4aaaaaaa4a8aaa9a1a19999a6a998a8a8a6a8a599a995a9a0a996a8a9a998a5a599a9998994999299889590058a98949a9a9a9498998991918899969988989896959589998699909988989999898595899989b9b4898285b885800a8a8884888a8a8481b9b98189b889868688888889b585b989b6898089b888898989b585b45858b934b534b9e8b930093858b4b1e53458b8b85c59e538b9313858b5e93c585930b5e93855e93058b8545859e8444528a924a924a9d8a8a009284444a1d52c48a8a84929d528a5d12848a9292c484840a5d928a5d92049d8444844787495189918991499c878900915147491c87c7898989919c51895c1187879191c79187095c07895c91879c87478646904850889f889048908688001f5046488886c6885088909f86885f10c68690905f9086089006885f46869f8684448b514b914b918ba04b445120008b84918b8bc484a0918b518b841160c49191840b84916091608b04a08444844787908a504aa34a908a234a475090008a87878a8ac750a3908a638a871087c79090630a87900790638a87a3874786464993895389a249935322494686930089c68689898953a293136289869386c69393620986890693624686a2864585524892889288a148455221488885920088c58588928852a185126188929285c58592610861880592854585a1804067a4a76427a7a424a7c080a4a780c0a4006780644d80804da4a78d8d408d0d8d67a4a76440808d80a74da40043836766a7a62726a6a7a7a6c383a7a683c3670066834c4c83838ca7a68c8c438c0c6766a7a68343838c03a64ca78242a56665a6a62625a582a6a5c2c2a6a58282660065824f4f828f8fa6a50f8f428fa56665a68f824282a602a54f4181a5a46564a4a52524c181a5a481c1a5a46481650081814e4ea48e8ea58e0e8e41a5a46564818e81414ea501a48c8d2b8c508d6b8c908d90abab509050abab4d4c8d8c004c904d8c6b8d108c8d0d0c90906b9090908d8c8c4d4c8d8c8f8c2a8f538c6a8f935393aaaaaa9353aa8f4c4f8c4c004f93138f6a8c0f8f8c0c9393936a8f93938c8c8f4c4f8e8f528f298e928f698ea95292a9a9a992528f8e4f4e924f004e8f128e690f0e8e8f699292928f8e92924e8f8e4f8e8d8d518e288d918e68a8a8519151a8a8914d8e8d4e4d914e00688e118d8e0e0d8d91689191918e8d914e4d8e8da39d9d56a328a3969d68235d9d9da3631da3a89696a896169668009d96a356a8a85663685d96a35d639d9da396969ca22b9c55a26ba2959c9c225c9ca2a2621cabab95956b951595a2009c955555abab95626b5c9ca25c62959ca295a19fa12a9f549f6aa1949f9f215f1fa1a16194aaaa94946a941494a1009faa5454aa5f94616a619fa15f94949fa19ea057a0299e979e69a05e9e9e20601ea0a09797a9a9179769979e97a000a9a95757695e97605e609ea0a097979e80409556559680595980969580c0c08096954096199596161595565596950055805695999996408099809559960043839594555483835858c395948394c38395944395189495151494555495550054839594989883438398039458958242579497545b82825b82c294979497c2821b9742941797941494975457825400579b94979b9b8242829402975b4181575697965a5a81819681c197819796c1971a96411716969756979657568157009a9a9796819a81415a970196a39f679f29a327a769a7239f9f5f1f63a3a36767a9a9a7a3699f63a75f69a9a9a7a700a3a79fa39f635fa7a39fa79ea2a2669e28a626a6685e229e9ea21e62a2a86666a89ea6a2686862a65ea6a8a8a69e00a2a65ea29e62a6a6a29ea19d2ba1659d6ba525a59d5d219da1a11d61abab65656b9da5a15d6b61a5a5a5ababa59d00a1615da19d9da5a5a19ca09c2aa064a46aa4249c9c5c2060a0a01c64aaaa64a06a9ca4a45c6a60aaa4a4aaa0a49c009c605ca0a09ca4a42d40a1a19e9e809ea1805e9e219ea11ea16140ad80ad9e8080a19ea1615e40ad80ad9e5e61a100806d806d806d00432c9da0a09d83839da09d5d9d2060a01da0ac43ac83a09d83835d9da060ac43ac83a09d5d608300836c036c836c2d429c9ca3a3a382829c239c5c9ca363a31c82ad42ad82a39c82635c9ca382ad42ad63a39c5c6d8200826d026d82412ca29f9fa29fa281819f229f5f1fa262a2ac81ac418181a29fa2625f9fac81ac415f62a29f816c8100816c016c2d469a9a8e8e5a5a8e8ead86ad4686ad46ad9a1a9a4e9a9a4e4e868e8e868e0e8e5a9a9a86866d066d8600866d86452c8d99998d8d59598d45ac85acac85ac454d9919994d99994d85858d8d598d0d8d85999985856c056c8500856c2d448c8c98988c8c5858ad44ad8444ad84ad984c98184c4c98988c84848c8c588c0c848498986d846d046d840084472c9b8f8f9b5b8f8f5b87ac47acac47ac871b9b4f9b9b4f4f9b8f8f87870f8f5b8f9b87879b076c876c876c8700) (by decide +kernel)

-- 47 vertices, verified total distance at most 5648.
set_option maxHeartbeats 8000000 in
theorem witness47 : Below 47 (bnd 47 + 4 + 4*47 - 76) :=
  ofBound (code := 0xc8c889888b8a88888a898b8a89884b4a494849484b4a8a89888b4b4a494889888b8a0b0a0908888b8a898b8a8988c400c48685848786858484454447468584878644474645878685848786858445444746868584870706050484878685c0c000818083824342414040434241434241408083828182818083818083828281808383828180828180830302010091a0a00057d4545191949794979420545791609191a0d4179794149794119451545791949751a097609194949760a090a3a3570056d7965090972397969763575690d79090a3171696979796971090505756a397965097966390a397966393a2a2d6560055969553939622969593625655a2d6939396161595139695965593535653a296959396956262a2969592a1a154d5550092959452949521955492615592a1d5929495151495129594555492529452a195619295949461a195918c43518c838c00919a8c83439a914383919a911a8c5a914c9191c34c119a51d19a0c838c515a5a4c918303838383908f428f508f828f00909990824299994282905990198f90904f9099c24f100f50d09959828f5082594f9082028282938e41818e538e988e009398938141939841818e5893189393934e1398c14e980e53d35358818e9381584e81810181928d408d808d52929b8d00409b928080929b401b8d5b924d9292924d129bc0d29b0d528d525b804d92805b808080009f45409f2aaa9f9f858540009fdf801faaaa4080859f456a6a855f9f80856a459f80aa5f85df80858505855f8080009e44439e9e29a9439e848483009ede431ea9a94483849e5e696984699e8384a9449e83835e84de84848404035e83839d4742a89d9d2887429d87dd82009da8421da89d478287875d686887689d8282a8479ddd825d870787878782025d829c46412bab9c9c8686419c9cdc8100abab411c869c46816b865c6b81866b9c9c81ab4686dc815c860686868181015c4ba34354638354438b94a3234394940083c3a38b834ba3a3a394144b9483a3a3548b830b8b8b8bc38b6383038383634aa24257576282a2428a9797224297a20082c2a28a824a17a2a297a24a978282a2578a8a0a8a8a82c28a626202828249a1418156566196a1418996962141c1a1008149a189819616a1a181a149968981a156898909896181c1898161018148a040608055558895a0404095952080c0a0008048a088a09515a09580a048558880a088888808886080c0808060004944a489c984a489598424a4448999998449a400c919c9a489c98499644984894464995989098984598404849989644847a7a788c8872788588798a74788a7988748c800c81887a788c887986748988847678858880807875887678798884b46a686a68bcb86268b5b8b9ba6464ba69b861bcb00cbcb86a68b4b869b66669b8b460b8b5b8b8606865b8b66869b4a45a5ca85a58a5a85258a458a9aa5854aa59aca1aca008aca85a5654a859a45659a8a8a0a8a5a5a8505859a8a65859e8d9e2b2a8dabab9e8d4d6a5e8d6bab1eaaab8d8dcd9e006acd6b4d8d6b6aabab0daa8d5eabaa4dabaa9e9e5eab8d9d8c9daa2a298c4caa9d8c6a695d8caaaa1da99d8c8ccc6a0069cc694c8c6aa9aaaa0ca98c5daa9d4caaa98c9d5daa9c8f9c8fa929288f4fa99c8f69685ca8a9a91ccf9c8f8fcf69006869684f8f0fa8a9a9a9a88f5ca89c4fa9a98f9c5c9f8e9f2b8ea8289f8e4ea85f8e686b1faba8a88ece9f8e6bce68008e686b4ea80eaba85fa8ab8ea8ab9f4e5fa88e9f4b8da58da929a9e98b254d8b698da54ba9a9a98ba54b654d69698b008de9a5a9650da90b8b8b8b4d8ba5a9a9e9658d4a8ca4a88ca8284ce88a24a48a688ca84aa8a8648aa44a8a4c6868a4008ce8a8a8640c8a0a8a8aa84c8aa48ca8e864498fa72bab8fab274feb898fa7896babab49ab496789a76b894f6beba7008f0fabab6789890989a7ab4f89678fabeb488ea6aa2aaa8e88264eea6a8ea688aaaaaa48a64866886a6a884e8eeaa600660eaaaa8888880888a6aa4eea668eaa9145a651a65555512685e64595a69585a69155a6856645919515959595116600a6d591a68551a685a605859166e6959044a55450a554e5502584944494a55484a59044a5846594909414659494109000a5d4a5a584508484a504949065e59347a4575753a487e45324a4974797935787a46447a4871797939713649797d79300a453a4a487078787a4e49793649246a7a75656522786e75296a79646a7925686866746a79616969296126796a7d692008652a7a7a706868667e796922e999f9f9f539f9f5953935f9fee991faeaeae59ae19ae9393935f13aeaeae999f5399006e6e6e93599f995f99939f2e989e9e9e9e52929e5852985e9eeeae1eaeaeae58ae185e929292ae12aeae98989e526e006e6e9892589e9e5e98922e9b9d519d9d9d51919d5bee9b5d9daeae1dae1bae5bae915d9191aeae11ae519b9b9d6e6e006e9d9b915b919d5d9b2e9a9c9c509c9c5a50909c9cee9a5caeaeae1cae1aae5a90905c90aeaeae109c509a9a6e6e6e005a9c9a909a909c5c9a2da18d8d8d615aa19a4dadad21adeda1619aad1aad5a4da1a1a14da19a9aadad0dad8d9aa15a006d6d6d9a61a18d992da0608c8c8c4c59a099adadad2099eda06059ad19ada04ca0a0994ca099adadad0c598c99a06d006d6d8c9960a0982da38f638f8f984f58a323adadad6398eda3ad58ad18a3a34fa398984fa30fadadada3588f986d6d006da38f98639b2da28e8e628ea29b4e5bad22adada2629bed1bad5bada2a2a24ea29b9b4ead0eadad9ba25b8e6d6d6d0062a28e9b9fa22ca79f629f27acacac5f22acac1f62acaca2679fa7a2a2a25fa2a767eca7a2ec675fa2a7a7a7a79f62006c6c6c9ea12c9ea69e61ac26acacac5e21acac1e61aca6a1669e5ea1a1a1eca1a66666a6a1eca65ea1a661a6a69e6c006c6c9da02c609da59dacac25acacac5d20acac1d609da5a065a05da0a065eca0a5ec65a5a0a5a55da09d60a5a56c6c006c9ca32c9c639ca4acacac2423acac5c63acac1c649ca4a3a3a35ca3a464eca3a3ec64a4a3a4a45ca49c63a46c6c6c00) (by decide +kernel)

-- 48 vertices, verified total distance at most 5910.
set_option maxHeartbeats 8000000 in
theorem witness48 : Below 48 (bnd 48 + 4 + 4*48 - 76) :=
  ofBound (code := 0x9b82db51919b429b829124db9ba49182db91421b64a451a4a49182825b11a49b6491a451825b64429b9b919b025ba481009d90dd509d9d41268190a6dd9ddd90811d90415066a690a6a65d81819d10a6a666905d50819d66419d9d90a6015d9c80004f8fdc409c9c8f25809ca5dc80dc8f401c8fa54f65a58fa5805c80a59c0f8fa565805c4f409c658f9c9c5ca500cf8a4f008f8acf965e8f8f9696965ecf561ecf4a8f8a4f8acf165e9e8a8acf4a0f8f569ecf0a4f569ecf8f8f4a8a9e8f51d18989009160d19595919160959520d15591d14989895160d11589a08911d149a0915551d109d155a04991919189a08b50d0908b00975fd0909790975f97571fd04b90d0508b8b175fd08b8b9f4b10d0579f900b50d09fd057904b909f908b878040c060a0008780478080605292209287408052c0879260804780a012a0c080a087878092a04007a0a092524792004286829fc25f820086824682945f54861f9454428294c286465f8214829f829fc2869f869f82949f4206549f940246948141885e9ec188810081814853935e93881e8153418893c181485e9e1381c1819e88889e939e81089e4193539e930148872e998d87ae4787ae008d994d99998d8d876e87aeae194d994d47ae8d878d6e59590d8799ae998d07ae8d598d476e8798862dad8c86ad468698008c984c98868c8cad6d864cad1846984c86ad8c588c6d86580c9898adad8c068c8c5886466d2f9a8888af8e88af488e9a009a9a4e8e888e88af6f1a4eaf4e489a8e88af6f5a8e0e885aaf9a9a08af8e5a8e8e6f8848d38d938d60a06085534d8d85009385208d9385538545934d604da04513a08d8585a00d85939345938da005538d9393a092d28c9f8c5f525f84844c8c840092921f8c8484524c44929f5f4c9f4412848c84849f0c4492929f928c8c04529f92928e94d45e9e8e83545e8e834e9483008e941e548383944e434e9e5e149e4383838e0e839e9443948e9e94548e03949e94abe9a9e32b572997a3a9979723a9970097aba9a3a9a397a317a36ba363696b97ab5763ab97e96ba9695763a3a9a99769a8aae856e22aa2289696a8969622a8aa0096a8a8a2a2a2966a16a268a262aa6a96aa56626a96e856a868a862a268a896e7a7ac2c55e195a1279595a7a7952195ac00a1a7a795a1a1a16c156167a195ac6c61ac55e76c956755a7a1a7619567a78b2e40c08b4b4054806e8080948b548094940080ae948b8b8b80c0148b804b6e8094aec00bae94408094544b94946e00428a2d4ac28a824253826d8253938a938293ad00828a938ac28a8282138a824a6dc293ad930aad93428293534a02936d2f41898949c152814181816f89529292928181af0089899281c1898981126f8149afc192af92098192414992526f019264508c908c50cc85a4904c24454c8585908c90908500a48c90a44c45858ca4108564850c905045648c8c058c90a490a48e664f4f8f8ea6ce84268f4e84444e8e848f848f8f8e00a64e8fa68e448484a60f0e6684448f4f8e668e8f048ea6a68f518d658d519183a5cd4d25914d8343918d83918391a58d00a54d91838d431183a5830d655143918d8d658d910391a5a58eaa86ce602a6046868e464e60aa4e206a8eaae0868e4e8600aaa08ea0a0a06a8e0ea0866aaaa08ea006a08e8e8646a0888dac2ccd5f885f484d8d484d5fac8d1f6c88acdf888d4d9f00ac9f8d9f8d9f6c880d9f9f6cac088d9f8d9f8d9f8848ab878c5e2bcc47875e474c8cab4c5e6b8c1ede87ab4c878cab9e009e9e8c6b8c9e9e870cab9e6b9e078c8c8c9e479e87a85d9da185a89d28a19da88545a8218568611da88545a1a1a1a8a10085a19d85856185855da1459da868059d6168a85d9ca75ca7a384a39c27849ca72344a7638467841ca7a344a3a3a3a7a30084849c84846384445ca3679ca763049c5c67a75b9ba983a9a229a29ba9839ba92243696283a9831ba2a243a9a2a283a20083839b838362a2435ba9699b9b6203a95b692f8b98eb2b4babafef98586fab8b986b8bab4baf6faf8b18ab986b8b8baf008babaf58ab0b986bafaf98ab4b586faf8b9a2e8a4aea2aeeaaae6e9a5a9aaa8aaa6a8a6e4aae1aae8a6aaa9aae8a8aaa008aaaae5a6a0a9a9aaeae5aaa4a8a6eae89992d2c49ecadedac596d998999ac89ac6cad6d498919ad996cac89ad8989ac0059acad996c09ad99ad4959acad896d649999a197579797a1599724979921579761a1e1a46419a117a4a16199a1a497590099a497a199649957a15961a497a498669856a396a39696265896239698635696a6a3e3a36618a316a6a3639858a696a600989896a356669863a358a6a6969a9a659555a295a29595255a9a2295956255e2a5a21aa265a5a2159aa262955aa59aa500a29a959a55655a62a295a5a5515d9dc4512a9daa8484919184449d916ac41d8491aa44516aaa915d4484116a8484918400aa919dc4aa9d0491919d5d9c505c2cc350839cac9083909c8343c3906c901c8350ac43906cac835c4383106c8383909000acac9cc3909c035c909c5b9b4f4f2bc5ab859b8f8f85459b856bc58f858f1b454fabab8f6b45855b6b850f8f8585ab8f00c5ab9b058f9b9b5b8f64804056c0964096279680249696a48056674080a464a496a416a7806780a4a4806456a48096c00080a7a4a7c0a467004266829555c2294295269582a69595698255a642829566a6a9a61582826982a6a6a66655c28295a90082c2a6a902a669814165c1975797284181259797a59757688181a541a5976517a8a5688181a581a557a56597c18181a800a8c1a56801a59a948989499aa354a3a39a5a239a5463949454a3491a89a3a3a39a146389895a4994635a949a099ad49400a3949489948b9993998b4ba2a25359a2995322999362934b53a2a2198b99a2a28b13624b8b595993620b93999399d39300a293938b928a984a988a52a1a19858a1985221929261a14a528aa118a198a1618a12584a8a615892980a92d29298a192008a92922f875c9cafa847289c479c6f9ca8a8876887a81c6faf87afa8a847685caf6f9c9caf8787af5cafaf0768a89c9c00af9c5b2e86a79bae9b46276e469ba79ba78686676ea71baeae8646a7a7ae675b9b6e9b86ae86aeae5b67ae069ba79b9b00ae885d2dada99d299d489d6d48a9a99d6988881d6da988adada948a95dad699d9d6d8888ad5dadad0869ad9d9da9ad9d00) (by decide +kernel)

-- 49 vertices, verified total distance at most 6156.
set_option maxHeartbeats 8000000 in
theorem witness49 : Below 49 (bnd 49 + 4 + 4*49 - 76) :=
  ofBound (code := 0x80838281818083828180838240434241414043428082818083828180838281808083828180838281404342410302010087008a2d8787ad874a8a478a8a87998a8a5987ad596d99199959d9998a87874a99d9879999470aad6d074a6dad8a999947868600892c4986ac868989468989869889585886ac986c98188958d8989886864998d886986c4609acac06496c46899898852f850088854885af888888458888859baf5b5b851b9b6f9b9b885bdb489b85859b9bdb85af6f45086faf05489b45889b848b2e8400ae844b84448b8b8b9a8b8b8484ae5a5a9a1a9a6eda9a8b5a844b9a84849a9ada0bae6e444b6eae049a9a448ba0a6498989008d8da68d264da089a6e620a08da64da08d8d89a0a660a066a060494d660da6a6a009a6668d49a0e68d60a6a388a54888a5008c8ca38c254c2388a5e54ca38ca588a38c8ca3a3a5634865a363a54c650ca5a5a308a3658c48a5e58c63a28b8ba44b8fa4008f4fa28f24e4228ba4a44fa28f8f8ba28f62a2a2a4624b64a20fa44f640ba4a4a24ba2648f62a4e48fa14a8a8aa78e8ea700274ea18ea7e7218a8ea74ea18e8e8aa1a761a1a1a1614a67670ea74ea10aa7a78e4aa1678e61a7e784a88484448f844f2800a88f8f508f6884844fa88f8f84908f50a8909084a8a8100f684fa88f685044cfa89004cfa8448f8747ab87872b8e874e8e00ab8e87538e6b8e874eab8e8e87939353ab931387ababab0e6b4e478e6b5307ceab938eceab47868646aa864d2a8d868d8d00aa6a86528daa8d864d928d8d86929252aaaa1286aa4daa0d6a52468d6a9206cdaa468dcdaa85858545a9854c298ca98c8c008c6985514ca98c8585918c8ca9919151a9a91185694ca90c6951458ca99105cca9458ccc408090aa94902ad09050806aaa00909494aa4094948054908050549014aaaa541090aaaa6a8094506a40aa90908080800043978393a9939329d3a95383699700939797a94397838357931753579313a9a9576993a9a9698397539343a9930383838342a8968292d292922868a85282969600929696a84292828256921652565612a8a8a86892a852688296929242a8820282824191ab95812bd19191816bab5191959500419595ab5591818155911551ab5511ababab6b9195516b81ab919141818101814159589981814c8c8c818c8c4c8c99984100588c59989919185958999898d98199984c990cd999988199988c41819901814080585b988f804f8f4f808f8f408f989b58005b8f1b9b98189b585b98989bd8800f9b4f9880d8989b40989b8f80809800439b835b5a8e8e834e8e4e838e9a438e9b8e5b005a1b1a9a9b9b9a5b5a839b9adb9b0e9a4e9a83db9b8e439b9a0383839b42599a825a4d8d8d828d8d4d829a99428d598d5a009a1a1999599a995ada829a994d9a0d999a9982da998d429a9a0282829d6d9e2d9d95ad9e9d9e9d95ad9e9d95559e1e1d9d005dad5e559e159dad5595955e5d9e9d95adad6dad9d6dad5dad955e9c9c6c9d2c9c94ac9dac9d9c94549d9c949c9d1d1c5d005cac9c549d1494ac54949c5d5c9d6c94acacacac9c6c5d5cac949f2f9f6f9c9c9f97af97af9c9f97579c9f1f9f9c1caf5c005f179f579c9797af579c9f5c5faf6f97af6fafaf9f975c5faf9e9f2e9e6eae9f9e969e96ae9f9e96569f1f1e9e9f5eae5f009f169e56569696ae5e9f9e5faeae6e969e6eaeaeae965f5ea2599099d99590629050a295a250229555599595595599199900a2159062559510a2d99999959950a299a2909062999990a1d858939893949361a153a1945453219458589494985498189300a1141361549498a1d898a19498539398a19393619898a09bdb5b926092979297a052a097575220975b5b971b9b579b179200a0971260579b9ba0db52a0979b92929ba09b92609ba3919ada5a91639196a396a3512396565196965a5a9a1a9a56a316910056961163da9a9aa39a51a396a391919a9a9a9163a28896488866486296882688a2882256a69696a2d68896a2566216a256009696a2a266a688a2c8a60866a28848629688a6a18b8b954b95654b61a18b258ba58b2155d59595a1558b95a1556115a1a10095958ba165a50ba1cba54b65a18ba561958ba04a8a8a946094644a8aa08a2454a48a20a0d49494a0548a94a054601494a00094a48aa064a40aa0ca8a4a64a08aa46094a397498989496397672789a3892357a78997a3d79797a3578917a357639797a30067a789a3c9a709a3a38949679789a7639ee79e9ea74d8d2967278d4d69a769a78d9e1e9e4d5e8d8d5ea79e9ee7a98da96700a70da969a7a7a79e8da967a98da75e9da6e69d9d664c8c2868268c4c8ca668a64c9d1d9d5d5d8c8ce6a69d9d66a88ca8a800a60ca668a6a6669d8ca85da88ca69c9ca5e59c2b654f8f4f6b258fa58fa56b9c4f9c1c8f5c5c8f9ce5a59cab65ab8f0fab00a5a5a56ba5ab659c8fa55cab8f9f9f9fa4e48e2a644e8e4e6a246aa48ea41f9f4e9f8e8e5f5f9f9fe4a48eaa64aaa40eaa00a4a4a46a8eaa649f8ea45faa87476c872c87922992ac47526987695292c787acac926c87ac929252ac8712a9c7698792a90087acac07aca96ca992ac47862f466f869186912868af465191866851afc686afaf916f86af919151c68611a8a8688691af0086af6f06afa846a891af85852e456e2b908590506bae455090856baeaec58585ae906e50ae9090abc5851090ab6b85aeae0085ab6e05aeae45ab90846d842d44932a938444536aad6a53938484adadc46d84ad939353ad9313aac4848493aa6a84adad00adaa6d0493ad44aa402f8b6f4b66804bafef268b8b40a68ba6af40a6afaf8b6f80afa68b80664baf808066a6a60b6fa6af00afaf8b80808000434a2e8a6eae65834a8aee258aa543a58aaeae43a583ae8a6e83aea58a83654aaea58365a5ae0a6ea58a00aeae03838383426d492d8949ad64828989ed2489a442a4a4adad426d82ad898982ada4ad826449a4a48264a4ad096dad8900ad8202828241886c482c8148ac67278888eca788a74141a7acac886c81aca78881ac48ac816767a7a7816ca7ac08acac8800818101813086469d86f0866286f0a246a2b022b0b0b0b01db05d5da28662a2a29d628686a2a25d869da24686a2b006b0b000707070308585459c85f08561a1f0a145b0b021b0b0b0b01c855c5ca19c61a1a1a16185859ca15c85a1a14585b0b005b070007070309f8484446084f08444a0f0a0b0b0b0201fb0b0b0a0845f5fa09f60a084a06084849fa05f84a0a044b0b0b0047070007030479e8787876387f0a347a3f023b0b0b0b01eb0b05ea3875ea3a39e638787a3635e879ea34787a3a307b0b0b070707000) (by decide +kernel)

theorem Large {n : Nat} (h : 46 ≤ n) (u : n ≤ 49) : Below n (bnd n + 4 + 4*n - 76) := by
  by_cases hn47 : n ≤ 47
  · by_cases hn46 : n ≤ 46
    · have eq : n = 46 := by omega
      subst n
      exact witness46
    · have eq : n = 47 := by omega
      subst n
      exact witness47
  · by_cases hn48 : n ≤ 48
    · have eq : n = 48 := by omega
      subst n
      exact witness48
    · have eq : n = 49 := by omega
      subst n
      exact witness49

end Carbon

-- Fifty

namespace Carbon

-- 50 vertices, verified total distance at most 6470.
set_option maxHeartbeats 8000000 in
theorem witness50 : Below 50 (bnd 50 + 4 + 4*50 - 76) :=
  ofBound (code := 0x8b849d8b84842a845d9d84aa9d5d9daa8b8b841dc4446ac4c46a9d84449d6a44848b8b8b4b0b4b8b4b8baa8404aaaa5daa8a008a839c5c838329835c9c83a99c839ca98a8ac31cc3436943c3699c838a9c6943834a8a8a4a0a838a4a8aa9a903a9a95c9b8e008e82825b8282289b5b9b82a88e829ba88e68c21bc2428242c2689b828e9b68420e4e8e8e4ea8828e4e8e5ba802a8a8819a8d008d2c815a8181ac9a5a9a818d8d819aac416cc11ac19a8141c16c41818d9a6c4d0d4d8d8d8dac818d4dac5aac01ac8c80998c00802b80598080ab995999ab8c8c8099c0406bc0196b998040c06b40808c998c4c0c4c8c4c8cab808cabab59ab00945c8f2e9c008fae9c945c9cae949c8f9c8f8f54ae1c946e8f4f8fae9c14ae9c94540fae6eae8f9c944f9494ae548f4f6e5c9b985b932d980093ad9b9b5b9bad9858939b939393ad1b986d185393ad9b13ad9b98589bad6dad93ad985398985b5893536d319a975a929a970092b1979a5a9ab19257929a927192b11a979a175292b15712b19a97929ab171b197b1975297715a5792529130999659b099960091b0969959999191569199967091b019b099165191965611b099b09199b0709696b0965151705956915d902f9d9590af9d95009daf959d5d9d909055901d956f90af90af9d15509d955510af6faf909daf509595af9590506f5d55a35ca69c9c5ca6a19ca30026666323632166a6a3631c66a6a3a361a69c9ca19ca1a19cdca1a1dc9c61a6dca361a69ca1a35c9ba75ba59ba75ba5a09b2700256567a7672065a5a7671b65a59ba760a59b9ba09ba0a09bdba0a0db6060a5dba75ba59ba0a79a9aa65aa49aa65aa49f6626002464a4a6661f64a4a6661a649a9aa65fa49f9a9f9a9fda9ada9f9fa65f5fa4daa65aa49a9fa39999a5599e99a559a3636525002363a3a5651e63a3a56519a39999a55e9e9e999e999ed999d99ed9a55e5ea39ea559a3995da79d9da4a7a29da45d27676424002267a7a4641d67a7a46462a79d9da49da2a29da2a2a2dd9ddda7dda462629da2a45da7a39886859898588685a363a3a363230045c5c54663a39898a318858685869846459858464585c5868598860605855898a38697a7978589a7975785892767a7a767450049c5c5a767a797978517898589579745499785454989c5098997850585895797a78896a6968988a6965689662666a6a6c8490048c896a666a69688891688899656964948c8894948880908889689a689885696888795a5958887a59555a5652565a5c7c74800479595a565a58887881587479555954887c7884847880807879595a588875594878694a4548786a494a4a464246446c6c64700a49494a464868786871447469454944686c6874794870706865494a4878631c16841c1818171812863a3a3632363a381a8a300a3a881a3a3814168a84181a868c1a881b171b1a8b181a3a371a8a801a8c030c06c402c808070802767a7a767a767a780aca700a7ac80aca780406cc04080ac6cb0ac80b070a7acb080a7ac70acac0044c42fc46b842b84846f662666a6a6aba666a68484a600a6ab6baba684446bc44484ab6fafab84afa6a6abaf8404ab6fabab6a43c32ec36e832a8383a5652565a583aaa565a5aa83a500a5436aaaa583aa6ac34383ae6eaeaa8383a5a5aaaeaa03aa6eaac26942c22d826d822982a4a4642464a482a9a464a4a982a400824269a9a482a969c24282ad6dada9ad82a4a4a9a9a902a96dc3438f836b4f2b838383a2ab83a26222a28f8fa2a2836b438f008fc3c3836ba2a2430fa2a2ab8f83834fab6262ab034fabab6ac242938282532a828261a1aa82a1a121a1939393a1826a42820093c2c2136aa1a14282a1a1aa93618253aa61aaaa0253aa8169c141928181522981a060a0a98192a020a0924192a08169c1810092c1411269a0a09281a0a0a960608152a9a9a9a90152918068c0408080805128809f5f9fa891919f1f9f6840919f80c0c08000919f4011689fa891809f9fa85f5f805151a8a8a8004490846cc42c84848450ac849e5e9e9e90909e1e846c44909e90c4c484009e9e44106c9eac90849e50ac5e5e840450acacac818797416b812b57818197ab878781ab5781474741c16b81976b174187870081c1c1978781ab87479787078797abab5701ab6a8086964080802a56808096aa868646aa5680469640c06a80866a164086960080c0c0468680aa869696860686aaaaaa560044698485958484842955858495a9854545a95584849544c4698585691544c4950084c485458584a9859595850504a9a9a9559443688389548383832889898394a8834949a85468839443c34389896814c3c3940083a88949898309899494895403a8a8a88898426c822c58828282ac8888829858824848acc26c829842184288886c82c2c2980082ac8848888808889898ac5802acac8a4a2f4d8d8daf868a6fc6afc68686468dc68a46af8a6f8daf86af86af868a468dafaf000d4d4a0a8d8a4a064daf8a6f8d868c8e4e2e4c6e8cae858e85c5aec58545458cc58eaeae8e6e8c8585ae85aeae8e458cae0e000c4c4e4c8c8e4e0585ae8e6e8c4b8b8d4d2d8d6d8bad898989c9adc98d49498bc98badad8d6dad8989ad89adad8d498b4d0d000b4b094b8b8d4d8b89ad8d6d314a8a8c4c888c718ab1c88888c8b1c88c48488a718ab1b18c88b18888b18ab1b18c484a4c0c000a4c084a8a8c718a88b18c4b304e8e8bb0878b708eb0c78787c78ec78b47478b708eb0b0b087b08787478eb0b08b0e4e4b0b008b4b074e8e8b708e87b08c90908c4c908ca1a0506160a0cca1a12120a09090a1a0908c9061609050a1a0a110a08c4c0c4c8c0060cccc619050a1a08c4b8b8f8f8b4f8f8ba09fa0605f9fcb8fa0201f9f8b8fa09f8f4f8f605f8f9fa09fa00f8b8b4b0b4b60005fcbcb8b8f4fa09f8a4a8a93939e53938a9fca9f5f5e9e9e939f1f1e938a939f9e9353935f5e139e9f9e9f4a8a8a4a0aca5f005eca9e8a93539f928e4e8e929ea252928ea2ce9e5e6222a2929e1ea2928e929e629252925e9e12a29ea20e4e8e8e4ecece5e00629ea28e925291918d4d8d8da2a1519161a1cda2622221a191a2a2a1918d916261915191a1a211a1a24d0d4d8d8d61cdcd620051a2a18d9131915b949b545b7151919b5b9b94b191919b915471941bb1919bb19151149bb11154949b91b171b194b194945100949bb1919a30905a9890585a7050b09a5a9a985890909a909070981ab0189ab09050989ab01058b09a90b0705098b098989000989ab097992f8f594f8f57596f97af9959998f578f8f99af8f6f97194f1799af8f579799af0f6faf998faf974f97af97af8f0097995d969d2e936e5393565d9d96ae9d5d9d935693931dae936e969353169dae1356969daeae6eae9d9396965396ae9dae930096925c959c2d5c6d5292555c9c95ad9c929c925592951cad926dad9252159cad1255959c92ad6dad9cad95955295959cad9200) (by decide +kernel)

theorem Fifty {n : Nat} (h : 50 ≤ n) (u : n ≤ 50) : Below n (bnd n + 4 + 4*n - 76) := by
  have eq : n = 50 := by omega
  subst n
  exact witness50

end Carbon

-- Step51

namespace Carbon

-- A cyclic-symmetry construction on 51 vertices, Wiener index 3396.
set_option maxHeartbeats 8000000 in
theorem witness51 : Below 51 (bnd 51 + 14 + 6*51 - 162) :=
  ofBound (code := 0xa191a1a151619191918181a12581a55121c18191c1a591a5a5a1a1c1814181811161818165a561659151a141a56541a501919000a350a3a390639080908080a32423a45090c08090c0a4a3a4a480a3c0804080801063a480649063644050a340a46490a400a28f00a24fa28f8f6282828f2682a24f22a6828fc2a68fc2a6a2a6c282a282824262820f66a682668f62a2424f6642a6028fa69050aa009da7909d2a5d90279daa90906a5090a7d01daa679d9daaa75d6aaad09daa10a75da7a7906aaa9d5067679d9d90a790ac8f4fa9009c2c8f9c295c8f8f9cac4f8f6ccf8fa9691cacac9c9c6ca95c9caccfa9ac0fa95ca9ac8f6c699c4f9c699c8f8fa951ab919ba8009b2b9191285bab919b6b5191a8d191ab681b9bab9b5b6ba8d19bab11a8aba8a85b6bab9151689b9b9b68a89191618989a12e9700a1896eae97a1a149ae49219789c9ae6e575749a11789ae97579789616e978989619709aea1aec9ae89c9a1978b638b96a32d8b00a3966dad4ba3a323ad4bcb968b56ad6da3564bad168b9696566d8b638b968b0b6396adada38bcbad96cba38a8a622f95a2a28a00af956fa24aa24a22af8aca956f55af4aa2558aaf15559595626f8a8a8a95950a62a2afafaf8acaa295ca8488845d2e886e9d9d00ae9d9d4484ae88ae8888481d6e849d9d84ae5daec48884489d6e5d8444c484ae0884ae88049d44c448838387875c2d9c6d9c9c00ad839c43adad87478787831c6d839c9cadad5c83c3876d479c435c83adc383ad07839c87034743c38685852f865b9b9b6faf9b0045859b86afaf8646866f851b9b859b5bafaf8685c59b6f4685455b85afc585af06059b86c546458b853085b08b8b4bb08e8e4500858e8b704b8ec58b4e85854e854b8e8b8bc585b0b08b700e458b0b8eb085b08505b04e708e45328a848a84b2b28a4a448d8d8d00844a8a728a8dc4844d844a4d848a8d8ab2c48472b28a8a0d44b20a8d8484b24d04b244728d833189b1898349b1898c438c838c00714989c3898c83834c83494c89898c83b1c38971b143890c8cb109b18383b14c038c43718a314f8a4f6b8f2b4a8fab8f8f4a71008aab8a8fcaab8fab4aabab8a6b8acab1abab710f8a8ab16b0ab1b1b14fb18ab18f8f715189306a895149912a9191aa709149aa0089c98991aaaa91aa49aa89896aaac9b011aa70b08989b06a0951b0b0b0b08970919132508b506c8b2c4b90ac90904b72908bac0090cb8b90acacacac4b6c8b8bb2accb7210ac8bb28b0bb26cb250b28bb2b2907290c7878787c7879ac79a9e479f9a9ac79ac787001f1e9a879a1a5f5e5a9f9ec79a879e479f5a9f9e9e5a9f5e075fda8787479f9e86c6868686c69999c69ea046c699998699c620001e99998660195ea0599e86c6999ea046a0599e9ea0595e600686d986a0469e8888c8c88888c8989848a09f98c898c88898201f00889898605f18a09f589888c848a09fa09f5858a09f08605f8888d8a09f48ceaf8e2f6996a9566f298e6f4ea98e96afaf8e96a900a9af4e56ce8e16af969656a96fa90e96a98e8e9669afaf8e694e968ea98dcdae952e686ea8556e288d8d4da8ae95aea88d95ae00a8cd4d55ae8d15559595a8a86ea80d95958d8dae68ae4d8d68a8958dad8ccc67972d576da78c6d27a78c4cadad9797a78ca7ad0057cc4c17ad8c9757976da7a797a70c8c978cadad67674c8c8ca7978a8a8e8a9797578a4a8e8e974e4a8e4a8a972060604eca5700a0a0178e8a975797caa08a0e8a978e0a97a060a08e8a4ea08e978d8989968996495689968d8d8d4d499649895f1f5f564dc99f009f89168d96965689c99f960d89968d099f9f5f4d8d89969f8d8b8c8b95958b8b4b558c958c4b8c4c8b954b5e5e1ecb554c9e9e008c8b155595959e8bcb8b950c0b958c5e9e9e8b4c8c8c959eac93d39b6c5b2c9b9aac9b5b9a9a9b9aac6c5a9a9a9aac1b1aac9b0093935313539bacac5ad35bac5a6c939a9b939b9a939353d2ab925d9d6b992b9d5dab9d9d99996b99ab9959991d99ab9d19ab920092525212ab9dab5d59d26bab599d929999929d52929294d4aa6a5c9c9c982a9c5caa989c98aa6a98989858aa1c98aa9c18949400145454aaaa9cd45c58586aaa989c949c98949454944193929595c1939255d28181c18181c19581c1819592559393925553521500131281c1818195959595c1939241939241520153944092c0979757929480d28080c08080c09797c0809294575792941752541400128080c0978097c0979740929440929452540094934296c2969356948282d38282c29682c28296c2569493935694531654141300c2828296968296c296934294934294025453328862a2882da26d62486dada272a2ad227288884888ad6dc8a288adada2b288c800b2a2c8b2adada26208adb28888ada272486131872fa18761a16faf476fa1a17171af214787876f87af87c7a1a1afafc7b187a100b1afc7b161afa1b107afaf878747a171866330862ea36e63a36eae4670a3a32370ae864686ae6e86a386c6aea3ae86c6b0b0a300b0aec6a363aeaeb00686ae867046a38383665d9d839a9d9a5d439d269a439aa6a65a9a9a1d839a1a9da65a5dc3839a9dc39da600a683665a839d8383669d03a643a6658585855c9c99999c9c5c45452599a599a5995999991c85a5199cc5595c9c8599a5c59c8500a5856559859c8505659ca5a5458464849b845b9b9898449b5b984424a4a49898985884981b9ba4185bc458989b849ba4c4a4840058846484849b9b046444a4a461a166a1a16b612b98d8aba626a1986ba621989858a69898a6ab18a16b5898d8aba161a666a65800aba198a1d86698a6a6a1a66563a36aa3a39a632aa5daaa9a25a3236aa55a9a9a9aa59a1aa5aa5aa36aaa9adaa5a3635a65a5a300aada9aa3a5659aa5a5a3a26462a26ca22c9962aca4d9a29924a4226c9959999999a4ac19a46c59a2d9ac9962a4a2a45964aca200a2d99999a464a2a4a4514091a96951a991912991808091808051915e5e1e69a9919e9e5e80a99e8040801180a9a9809e9ec091009e9e4069c0a9910090504250a86890a8908228908282909082502060609068a860a0a0a082a8828242a81082a0a88290a0c2a000a0c2426802a890418f4f674fa78f8fa78f81278f81814f8f815f1f5fa78f679f5f9fa79f8141818181a70f819fa7c18f9f9f9f0067c1418f01a78d4066678da7c0a6a7808d27264d8080a6a6c08d80a64d67a64da6808d8d8040808080a6660da7668d8d40c067008da6a6a700658c42a9698ca9c2a529828c82254ca582a582c28c69a54ca5a54c8c828c828242a58282a9650c8c658c6942c2a5008c02a5a941648e8ea868a4a8c18e28814e8124a4a4818e81c14e68a44ea4a48e8e8141818181a4810ea8648e8e64c168418ea400a801a4848730878487c492b04447c4704484b07087478787848784879284925292525212b04770b08444b084b08407b0b00487009292328386868683b2c394c3434683724386b27286468683838683869494945414545472b24643b283b2b283b2830686b20394009488318585888893b1c548c5454585717188b18888488885859385885393935313534871b18545b185b1b108b1850588b1939300) (by decide +kernel)

end Carbon

-- Step52

namespace Carbon

-- 52 vertices with cyclic symmetry of order 6, Wiener index 3547.
set_option maxHeartbeats 8000000 in
theorem witness52 : Below 52 (bnd 52 + 14 + 8*52 - 260) :=
  ofBound (code := 0xc73187498947874b8b8b87898b87898bb189b187b189b187b18bb1898987878b8b8b4b894987470bb109b107b17147714b7149c60086308a488846864a888a86888a86b08ab088b086b088b086b08a8a888886868a468a4a884886b00ab008b006487046704a70338100c1b385b383b381818585838381854183458143814583438141c183c181c18583b381b385b373417345734305b303b301b38032c00080b284b282b280808484828242844082448040804482428084c082c080c0b282b280b284427240724472b204b202b200498f898900898f968f8f96a727a74f898fa78967678f898f965696c989168fa7564f67960f4956c9894f099689a7a7a796c98f498e4888888e00888e958e8895a626a64e8e8ea6886666c8888e9555954e88158ea655c866950e4855a6884e08958848a6a695c88e478d87878d8d00878d944d8794a525a5658d8da5876594c7878d9454544d87148da554c765940d4787a5874d07948d47a5a594c78c468686938c8c00868ca44c8693a42464648c8ca4865393c6868c93a4534c86138c4653c664930c9386a4864c06c68c46a4a4934b918b8b91929191008b29a9518b92a98b69699191a9925292cb8b9191a952518b12114b52cb69920b928ba98b5192cb914ba9a9904a8a8a8a9097909000a828a8508a97a88a6868909090975797ca8a1790a857508a97104a57ca68500a978aa88aa897ca904aa8ab8da2a18d8d4da22ba10061a2a18d62a22221a16261a1abcd8dcda2cd4dab8d8d6b6bababa20da16ba2a14d8dab8da2a1ab62618caaa0a1a08c8c4ca12a610060a1a08c60a12120a061a1a0aacc8ccc6acc4caa8c8ca06aaaaaa10caa6aa1a04c8c608ca1a0aa61af91a09f2f9f919151a09160005fa09f605fa0201f9fd1a09fafd191916fd151af91119f6fafafa091af6fa09f51605f91a09faf90ae9e9f9f2e9e9090509e905f005e9f9e5f5e9f1f1e90d09f9eaed090906ed050ae9f109e6eaeae5090ae6e9f9eae5f5e909f9ead8f9ea34f9e2da38f8f9e9e8f5e006323a35e639e1ecf8fcf9ea3adad8f8f6dcf4fad9e0fa36dada34f8fad6d9ea3ad5e638f9e8eaca2a38e4ea32ca28e62a3a28e63002322a26362a3acce8ecea3a24eac8e8e6cceacaca30ea26ca3a24e8eac6ca3a2ac63628e8282a042a0a4656482a0a46060a525240064a020a065c2a0c2824282a4c282a5a4a5a0826564a5a042a5a4a0a5a46082a502a4828181419f9f9fa964698129a95f5fa4246400699f1f9f81c19fc18141a4a9c181a4a99f9f816469a4a941a4a99fa4815f81a401a980809e40809e9ea869682928a85e5ea99e6900689e1e4080c09ec080a8a9a8c080a9a99e9e806968a9a840a9a89ea8805e80a900858545a36785a3a3a768a82827a7636323a3680067a3854585c5a3c5a8a7a8a7c58567a8a3a38568a3a8a745a8a705a7856385a88484a244676684a2a2a662a72726a662a222a2670066c4844484c4a284a7a6a7a6c46766a7a2a284a6a2a7a644a7a704a6846284838343a1a5666583a1a16161a62625a565a121a16600a1c3834383c3c383a6a5a6a5836665a6a1a1a6a5a1a6a54383a603a583618080984080c098539c938080c093c093c098409cc080001c5c93581898539858135c98539c8093939398409cc0935c80c08058008585459b9285c59d529b928585c592c585c59d459bc51d001b5b925d5b9b529b5d12929d529b859292929d459bc5055b85c5855d84849a449a9784c49c57c4978484c497c484c49c449a5c1c001a5a97175a9a579a5c97979c579a84c497979c449a5c045a84c4848383439956999683c39b96c3968383c399c383c39b43965b1b0019595b16599956998396969b569999c396969b43835b035983c3828298429a55989582c2c295c29582824298c282c29a58955a1a0018985a15589855988295959a554298c295959ac2825a02588281814199c199549d948181c194c1948199419dc181c11d5d94591900549959145d99549d8194949999419dc1949481c18159015d8eaace9b8e4e548e942ace6a948e944e8e8eaaaa9bce945b1b5b9454009b8e14aa9b546aaa0e94aaaa6a4e8e94949b5b9bce948eaf8d9acd2f8d4d538d934dcd6f938d93cd8d8dafaf9a53935a1a5a939a009a8d13afaf536faf0d9393af6f4d8d938d9a5a9acd938caecc99922e8c4c528c924ccc6e928c99cc8c8caeae925292591959ae9900998c1292ae526eae0c9292ae6e4c8c928c995999ccad9198d191972d915157919751d16d97ad98d19191ad58975797581817ad980098911197ad576dad919797ad6d51d1979198589890acd09d5690962c905096909650d06cacac9dd090901d5d9656965d9016ac9d009dac1096ac566c50909696ac6c9dd096909d5dab8f9ccf4f558f952b8f6b958f954fcf8fabab9ccf8f5c1c5c9555959c8f15ab9c006bab0f95ab556b4f8f9595ab5c9ccf958f9cab46868667c654462b946ba727a79486a7a7ab67678694ab9486945454a7ab14866b00aba79494866b86a7869406a7a746ab94c64baa8b8b9366cb534b2a8b6aa626a6938ba6a6aa66665393aa938b936a53a6aa138b8b00aaa693930b6a8ba68b93cba6a64baa93af4a8a8a2f9265ca524a928a6fa525a5658aa5a5af65925292af928a8a6f52a5af12928a00afa592920a6f8aa58a92caa5a54aaf49ae8989492e9764c957a497896ea424646489a4a4ae89975797ae9717896e57a4ae97978900aea48997096e89a4ae97c9a4a449ad48888856482d9669c829a996886da9ad696988a9a99688965696adad16886d56a9a996968800ada98896086d8848ad96c8a9a947ac8787c755472c9568a828a895876ca8ac686887a8ac9587955595a8ac15876c55aca89595870087a88795076ca847ac95c7a833827342b390b3902b506b90ab50828242abab82909090abc2824282909082ab506b6b10abb3abb3009073c273abb382b302b382813241724fb28fb28f2a816a8faa4f818f41aaaa818f818faac181416a8f8f81aa4fb26a0faab2aaaa008f72c17281b281b201b2338073402f4eb38eb38e80806f8eaf4e8e8e40afaf8040808eafc0804e6f8e8e80afafb36f0eafb373af008e73c0b380b380b300853245728d2e4db28db24d85856e8dae858d8d45aeae8545858daec5ae4d6e8d8d85b2aeb26e0daec572ae008d7205b285b285b233847344b38c2d4cb38cad4c84846d8cad848c8c44adc48444848cad84ad4c6d8c8cadb3adb36d0c73c473ad008cb304b384b3848332437291b2912c51b291ac5183836cacac83919143acc3834383919183ac516c9111acb2acb26c9172c372ac0083b203b283b271483188a04888c89ca088606088a0a060b1a020a0b15c1c5c9cc89c9c8888c89c5ca0c89c8848a0b188b108b188009c71a0719c477087309f9f4787c79b9f875f5f879fb05fb09f1f9f9b5b1b5b9bc75b9b8787c79b9f9fc79b874787b087b007b09b009b709f70714631869a9e9e4686c69e9e865e5e869eb15eb19e1ec69a5a1a5a9a9a5a9a8686c6469e9ec69a86b186b186b106719a009a719e4b708b30cb99a3a34b8b8ba3a38b636323a3b063b0a399cb99591959cb9959998b8b8b4ba3a3cb990bb08bb08bb0a37099009970714a318a8aca98a2a24a628aa2a28a62a222a2b162b15898ca9858188aca9858988a988a4aa2a2cab10ab18ab18a71a271980098497089304989c99da1a1616189a1a189b0a121a1b0611d5d9dc99d5d8989c99d5d9dc99d8949a1a189b009b089b09d70a1709d00) (by decide +kernel)

end Carbon

namespace UpperBridge

open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open scoped BigOperators
open Classical

variable {n : ℕ} {g : Carbon.Table}

private theorem pathBound (r : Carbon.Route n g) (H : SimpleGraph (Fin n))
    (ha : ∀ u v, H.Adj u v ↔ g u.val v.val = 1) (x y : Fin n) :
    H.Reachable x y ∧ H.dist x y ≤ g x.val y.val := by
  by_cases e : x = y
  · subst y
    exact ⟨SimpleGraph.Reachable.rfl, by rw [SimpleGraph.dist_self]; exact Nat.zero_le _⟩
  have hne : x.val ≠ y.val := fun h => e (Fin.ext h)
  obtain ⟨z, hz, hstep, hlt⟩ := r.step _ x.isLt _ y.isLt hne
  let t : Fin n := ⟨z, hz⟩
  have adj : H.Adj x t := (ha x t).mpr hstep
  have small : g t.val y.val < g x.val y.val := hlt
  obtain ⟨reach, bd⟩ := pathBound r H ha t y
  refine ⟨adj.reachable.trans reach, ?_⟩
  have tri := adj.reachable.dist_triangle_left y
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr adj] at tri
  omega
termination_by g x.val y.val
decreasing_by exact small

private theorem degreeBound (r : Carbon.Route n g) (H : SimpleGraph (Fin n))
    (ha : ∀ u v, H.Adj u v ↔ g u.val v.val = 1)
    (x : Fin n) [Fintype (H.neighborSet x)] : H.degree x ≤ 4 := by
  have hf : H.neighborFinset x = Finset.univ.filter (fun y : Fin n => g x.val y.val = 1) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, ha, and_iff_right (Finset.mem_univ y)]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hf, Finset.card_eq_sum_ones, Finset.sum_filter]
  have h := Carbon.sumFin (n := n) (fun j => if g x.val j = 1 then 1 else 0)
  exact Nat.le_trans (Nat.le_of_eq h) (r.cap x.val x.isLt)

/-- A valid table with two units of slack in the ordered sum supplies a
strict Wiener comparison in the project's unordered convention. -/
theorem below {b : ℕ} (hn : 0 < n) (h : Carbon.Below n b) :
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < b / 2 := by
  obtain ⟨g, r, cost⟩ := h
  let H : SimpleGraph (Fin n) := {
    Adj := fun x y => g x.val y.val = 1
    symm := ⟨fun x y hxy => (r.symm _ y.isLt _ x.isLt).trans hxy⟩
    loopless := ⟨fun x hxx => by
      have h0 := (r.zero _ x.isLt _ x.isLt).mpr rfl
      exact Nat.zero_ne_one (h0.symm.trans hxx)⟩ }
  have ha : ∀ u v, H.Adj u v ↔ g u.val v.val = 1 := fun _ _ => Iff.rfl
  clear_value H
  have paths := pathBound r H ha
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨H, ⟨⟨fun x y => (paths x y).1⟩, ?_⟩, ?_⟩
  · intro x
    exact degreeBound r H ha x
  · have bound : (∑ x, ∑ y, H.dist x y) ≤ Carbon.total n g := by
      calc
        _ ≤ ∑ x : Fin n, ∑ y : Fin n, g x.val y.val :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => (paths x y).2
        _ = ∑ x : Fin n, Carbon.tot n (g x.val) :=
          Finset.sum_congr rfl fun x _ => Carbon.sumFin (n := n) (g x.val)
        _ = Carbon.total n g := Carbon.sumFin (n := n) (fun i => Carbon.tot n (g i))
    unfold wiener
    omega

end UpperBridge

private theorem UpperBridge.fromCert {n b lim : ℕ} (hn : 5 ≤ n)
    (h : Carbon.Below n b) (hl : b / 2 ≤ lim) :
    ∃ H : SimpleGraph (Fin n), OMA.S_chemical_graph_minimum_wiener_index_four_regular.Chemical H ∧
      OMA.S_chemical_graph_minimum_wiener_index_four_regular.wiener H < lim := by
  obtain ⟨H,ch,lt⟩ := UpperBridge.below (by omega) h
  exact ⟨H,ch,Nat.lt_of_lt_of_le lt hl⟩

open Carbon Carbon.Splits
open OMA.S_chemical_graph_minimum_wiener_index_four_regular

theorem CarbonFinite.lowerTwo : OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R1.H1 := by
  intro n hn G hc cl ds
  obtain ⟨d,h,hd,tri,eq⟩ := LowerBridge.transfer hn hc cl (.inl rfl) ds
  change L2 n ≤ _
  rw [← eq]
  by_cases hs : n ≤ 41
  · rw [(Carbon.Splits.small hn hs).1]
    exact Nat.div_le_div_right (lower hn h)
  obtain ⟨u,hu,v,hv,p,q⟩ := Low.deficientPair h
  have := Third.lower h u v hu hv p q
  have := lowerPlus (by omega) h
  rw [(Carbon.Splits.big (by omega : 42 ≤ n)).1]
  omega

theorem CarbonFinite.witnessTwo : OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R1.H2 := by
  intro n hn hu
  change ∃ H : SimpleGraph (Fin n), OMA.S_chemical_graph_minimum_wiener_index_four_regular.Chemical H ∧ OMA.S_chemical_graph_minimum_wiener_index_four_regular.wiener H < L2 n
  by_cases h : n ≤ 41
  · exact UpperBridge.fromCert hn (interval hn h) (Nat.le_of_eq (Carbon.Splits.small hn h).1.symm)
  · exact UpperBridge.fromCert hn (Middle (by omega) hu) (Nat.le_of_eq (Carbon.Splits.big (by omega : 42 ≤ n)).1.symm)

theorem CarbonFinite.lowerFour : OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1.H1 := by
  intro n hn G hc cl ds
  obtain ⟨d,h,hd,tri,eq⟩ := LowerBridge.transfer hn hc cl (.inr rfl) ds
  change L4 n ≤ _
  rw [← eq]
  by_cases hs : n ≤ 41
  · rw [(Carbon.Splits.small hn hs).2]
    exact Nat.div_le_div_right (lower hn h)
  rw [(Carbon.Splits.big (by omega : 42 ≤ n)).2]
  have lb := lowerSharp (by omega) h
  rw [hd] at lb
  split
  · have := Third.lowerH2 h (by omega) hd
    omega
  · have ht : ∀ x, x < n → ∀ y, y < n → ∀ z, z < n →
        d x y = 1 → d y z ≤ 2 → d x z ≤ 3 := by
      intro x hx y hy z hz he f
      have := tri x hx y hy z hz
      omega
    have hf := Plus.strongH2 h (by omega) hd ht
    split
    · have := hf.2 (by omega)
      omega
    · have := hf.1
      omega

theorem CarbonFinite.witnessFour : OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H2_R1.H2 := by
  intro n hn hu
  change ∃ H : SimpleGraph (Fin n), OMA.S_chemical_graph_minimum_wiener_index_four_regular.Chemical H ∧ OMA.S_chemical_graph_minimum_wiener_index_four_regular.wiener H < L4 n
  by_cases h : n ≤ 41
  · exact UpperBridge.fromCert hn (interval hn h) (Nat.le_of_eq (Carbon.Splits.small hn h).2.symm)
  rw [(Carbon.Splits.big (by omega : 42 ≤ n)).2]
  split
  · by_cases h45 : n ≤ 45
    · exact UpperBridge.fromCert hn (Middle (by omega) h45) (by omega)
    by_cases h49 : n ≤ 49
    · exact UpperBridge.fromCert hn (Large (by omega) h49) (by omega)
    · exact UpperBridge.fromCert hn (Fifty (by omega) (by omega)) (by omega)
  · rw [if_pos (show n ≤ 55 by omega)]
    have hh : n = 51 ∨ n = 52 := by omega
    rcases hh with rfl | rfl
    · exact UpperBridge.fromCert hn witness51 (by decide)
    · exact UpperBridge.fromCert hn witness52 (by decide)

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1
open Classical


theorem regularThrough45 (n : ℕ) (hn : 5 ≤ n) (hu : n ≤ 45) (G : SimpleGraph (Fin n))
    (hc : Chemical G) (hmin : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H) :
    ∀ x, G.degree x = 4 := by
  intro x
  by_contra hne
  have hlt : G.degree x < 4 := by
    have h := hc.2 x
    omega
  have hcl : ∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v :=
    fun u v hu hv huv => deficient_clique G hc hmin u v hu hv huv
  let S := (Finset.univ.filter fun v : Fin n => G.degree v < 4)
  have hmem : ∀ v, v ∈ S ↔ G.degree v < 4 := by intro v; simp [S]
  have hs : S.Nonempty := ⟨x,(hmem x).mpr hlt⟩
  have hcl' : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v :=
    fun u hu v hv huv => hcl u v ((hmem u).mp hu) ((hmem v).mp hv) huv
  rcases deficit_two_or_four hn G hc S hs hmem hcl' with h|h
  · have lb := CarbonFinite.lowerTwo n hn G hc hcl h
    obtain ⟨H,hH,hW⟩ := CarbonFinite.witnessTwo n hn hu
    exact (not_lt_of_ge (hmin H hH)) (lt_of_lt_of_le hW lb)
  · have lb := CarbonFinite.lowerFour n hn G hc hcl h
    obtain ⟨H,hH,hW⟩ := CarbonFinite.witnessFour n hn (by omega)
    exact (not_lt_of_ge (hmin H hH)) (lt_of_lt_of_le hW lb)

#print axioms regularThrough45
#print axioms CarbonFinite.lowerFour
#print axioms CarbonFinite.witnessFour
end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1

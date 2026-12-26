import CarbonFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Valence deficits in minimum-Wiener chemical graphs

This file assembles the two comparison results with our earlier
deficit-four proof. Order 46 was previously settled by Wangchaohong Ke.
At orders 47 and 49, the formal conclusion below still allows a pair of
adjacent degree-three vertices. See the separate completion argument.
-/
/-! Credit: @mrjohnson27
    The deficient vertices form a clique (Knor–Škrekovski–Tepeh,
    MATCH 81 (2019) 119–132, Proposition 6; arXiv:2303.11405 Observation 3).
    Prove it from the exact Wiener
    index encoding, then reduce to one, two, or three deficient vertices.
    Their degree sum has even total deficiency by handshaking. -/

namespace CarbonExtended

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


end
end CarbonExtended
-- Credit: @bigdog69-lab

/- A stronger reduction for deficit two, after R1 through order 45.

The comparison threshold now depends on the two possible degree
profiles. With a single vertex o of degree two, an additional term
n−45 pays for pairs beyond the three radius-three balls at o and its
neighbours. The key is to compare accessible neighbours across a
distance-three pair, charging collisions to repeated visits in a ball.
With two adjacent degree-three vertices, count at the four stems too,
treating a triangle separately.

The comparison graphs of Wangchaohong Ke (Zenodo 10.5281/zenodo.25626203)
at 46, 47, 49 have Wiener indices 2672, 2805, 3078. At order 46 both
profiles are excluded. At 47 and 49 this rules out the lone degree-two
profile. The two residual cases allow comparison with the actual index
of the input graph. -/

namespace OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R2
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open Classical

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ G : SimpleGraph (Fin n), Chemical G →
    (∀ u v, G.degree u < 4 → G.degree v < 4 → u ≠ v → G.Adj u v) →
    (∑ i, (4 - G.degree i)) = 2 →
    ((∃ u : Fin n, G.degree u = 2 ∧ ∀ w, w ≠ u → G.degree w = 4) ∧
      (if n ≤ 17 then n*(n-3) + 1 + (2*n-24) else
      n*(3*n-23)/2 + 7 + (n-27) + 3*(n-45)) ≤ wiener G) ∨
    ((∃ u v : Fin n, G.Adj u v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧
      ∀ w, w ≠ u → w ≠ v → G.degree w = 4) ∧
      (if n ≤ 17 then n*(n-3) + 1 + (2*n-24) else
      n*(3*n-23)/2 + 8 + 2*(n-36) + 4*(n-48)) ≤ wiener G)

def H2 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 49 → n ≠ 48 →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H <
      (if n ≤ 17 then n*(n-3) + 1 + (2*n-24)
       else if n ≤ 46 then
         min (n*(3*n-23)/2 + 7 + (n-27) + 3*(n-45))
           (n*(3*n-23)/2 + 8 + 2*(n-36) + 4*(n-48))
       else n*(3*n-23)/2 + 7 + (n-27) + 3*(n-45))

def H3 : Prop := ∀ n : ℕ, (n = 48 ∨ 50 ≤ n) →
    ∀ G : SimpleGraph (Fin n), Chemical G →
    (∃ u : Fin n, G.degree u = 2 ∧ ∀ w, w ≠ u → G.degree w = 4) →
    n*(3*n-23)/2 + 7 + (n-27) + 3*(n-45) ≤ wiener G →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

def H4 : Prop := ∀ n : ℕ, 47 ≤ n →
    ∀ G : SimpleGraph (Fin n), Chemical G →
    (∃ u v : Fin n, G.Adj u v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧
      ∀ w, w ≠ u → w ≠ v → G.degree w = 4) →
    n*(3*n-23)/2 + 8 + 2*(n-36) + 4*(n-48) ≤ wiener G →
    ∃ H : SimpleGraph (Fin n), Chemical H ∧ wiener H < wiener G

theorem main : H1 → H2 → H3 → H4 → OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1.H1 := by
  intro lower finite single pair n hn G hc clique deficit
  rcases lower n hn G hc clique deficit with ⟨degree,hg⟩|⟨degree,hg⟩
  · by_cases hr : n = 48 ∨ 50 ≤ n
    · rw [if_neg (by omega : ¬ n ≤ 17)] at hg
      exact single n hr G hc degree hg
    obtain ⟨H,ch,hw⟩ := finite n hn (by omega) (by omega)
    exact ⟨H,ch,hw.trans_le (by split_ifs at hg ⊢ <;> omega)⟩
  · by_cases hr : 47 ≤ n
    · rw [if_neg (by omega : ¬ n ≤ 17)] at hg
      exact pair n hr G hc degree hg
    obtain ⟨H,ch,hw⟩ := finite n hn (by omega) (by omega)
    exact ⟨H,ch,hw.trans_le (by split_ifs at hg ⊢ <;> omega)⟩

end OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R2
-- Credit: @bigdog69-lab
/- For the degree-two profile, the important step is cross.
Count neighbours on opposite sides of a pair at distance at least
three. A collision costs excess in the radius-three ball, and each
such unit can affect at most three relevant targets. The bound at
the better of the two neighbours pays for at least n−45 additional
long pairs or units of excess distance, after allowing for collisions.

For the adjacent degree-three profile, count the four other neighbours.
If there are fewer than four distinct neighbours, the triangle forces
extra losses at both ends. See also Wangchaohong Ke, Zenodo
10.5281/zenodo.25626203, for earlier bounds and the order 46 result.
The radius-three and neighbour counts here work for the given degree
profiles without a global minimality assumption.
-/
namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

noncomputable def ball (G : SimpleGraph (Fin n)) (a : Fin n) (k : ℕ) :=
  univ.filter (fun x => G.dist a x ≤ k)
noncomputable def away (G : SimpleGraph (Fin n)) (a : Fin n) (k : ℕ) :=
  univ.filter (fun x => k < G.dist a x)
noncomputable def via (G : SimpleGraph (Fin n)) (a y : Fin n) :=
  (G.neighborFinset a).filter (fun s => 1 < G.dist a y ∧ G.dist s y ≤ 2)
noncomputable def excess (G : SimpleGraph (Fin n)) (a y : Fin n) :=
  (via G a y).card - 1

theorem first (hc : G.Connected) (h : x ≠ y) :
    ∃ z, G.Adj x z ∧ G.dist z y + 1 = G.dist x y := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
  cases p with
  | nil => exact False.elim (h rfl)
  | @cons _ b _ e p =>
    have he := dist_eq_one_iff_adj.mpr e
    have le := dist_le p
    have tr := hc.dist_triangle (u := x) (v := b) (w := y)
    rw [Walk.length_cons] at hp
    exact ⟨b,e,by omega⟩

theorem total (G : SimpleGraph (Fin n)) (a : Fin n) (k : ℕ) :
    (ball G a k).card + (away G a k).card = n := by
  simpa only [ball, away, not_le, card_univ, Fintype.card_fin] using
    card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun y => G.dist a y ≤ k)

theorem one (hc : G.Connected) (a : Fin n) :
    (ball G a 1).card = G.degree a + 1 := by
  have he : ball G a 1 = insert a (G.neighborFinset a) := by
    ext x
    simp only [ball,mem_filter,mem_univ,true_and,mem_insert,mem_neighborFinset,
      ← dist_eq_one_iff_adj]
    rw [eq_comm (a := x), ← hc.dist_eq_zero_iff]
    omega
  rw [he, card_insert_of_notMem, card_neighborFinset_eq_degree]
  simp

theorem flip (G : SimpleGraph (Fin n)) (f : Fin n → Fin n → ℕ) :
    (∑ x, ∑ y ∈ G.neighborFinset x, f x y) =
      ∑ y, ∑ x ∈ G.neighborFinset y, f x y := by
  have eq (x : Fin n) : G.neighborFinset x = univ.filter (G.Adj x) := by
    ext y
    simp
  simp_rw [eq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [G.adj_comm]

theorem edge_dist (hc : G.Connected) (h : G.Adj x y) (z : Fin n) :
    G.dist x z ≤ 1 + G.dist y z := by
  exact (hc.dist_triangle (u := x) (v := y) (w := z)).trans
    (by rw [dist_eq_one_iff_adj.mpr h])

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

/-- Beyond the first sphere, a branch via s has at most four sites
per available forward edge, counting both subsequent layers. -/
theorem branch (hc : Chemical G) (has : G.Adj a s) :
    (univ.filter (fun y => 1 < G.dist a y ∧ G.dist s y ≤ 2)).card ≤
      4 * (G.degree s - 1) := by
  let U := (G.neighborFinset s).erase a
  let C := fun z => (ball G z 1).erase s
  have incl : (univ.filter (fun y => 1 < G.dist a y ∧ G.dist s y ≤ 2)) ⊆
      U.biUnion C := by
    intro y hy
    obtain ⟨h1,h2⟩ := (mem_filter.mp hy).2
    have hs : s ≠ y := by
      intro eq
      rw [←eq,dist_eq_one_iff_adj.mpr has] at h1
      omega
    obtain ⟨z,hsz,hzy⟩ := first hc.1 hs
    have hza : z ≠ a := by
      intro eq
      rw [eq] at hzy
      omega
    exact mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨hza,(G.mem_neighborFinset _ _).mpr hsz⟩,
      mem_erase.mpr ⟨hs.symm,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩⟩
  have per (z : Fin n) (hz : z ∈ U) : (C z).card ≤ 4 := by
    have hz' := (G.mem_neighborFinset _ _).mp (mem_erase.mp hz).2
    have hm : s ∈ ball G z 1 := mem_filter.mpr
      ⟨mem_univ _, (dist_eq_one_iff_adj.mpr hz'.symm).le⟩
    unfold C
    rw [card_erase_of_mem hm,one hc.1]
    have := hc.2 z
    omega
  calc
    _ ≤ ∑ z ∈ U, (C z).card := (card_le_card incl).trans card_biUnion_le
    _ ≤ ∑ _ ∈ U, 4 := sum_le_sum per
    _ = _ := by
      rw [sum_const,smul_eq_mul,mul_comm]
      unfold U
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr has.symm),card_neighborFinset_eq_degree]

theorem how_many (hc : G.Connected) (a y : Fin n) :
    (if G.dist a y ≤ 3 then 1 else 0) + excess G a y =
      (if G.dist a y ≤ 1 then 1 else 0) + (via G a y).card := by
  by_cases h : G.dist a y ≤ 1
  · have he : via G a y = ∅ := by
      simp [via,not_lt.mpr h]
    unfold excess
    rw [he,card_empty]
    split_ifs <;> omega
  by_cases h3 : G.dist a y ≤ 3
  · have hne : a ≠ y := by rintro rfl; simp at h
    obtain ⟨s,ha,hs⟩ := first hc hne
    have hpos : 0 < (via G a y).card := card_pos.mpr ⟨s,mem_filter.mpr ⟨
      (G.mem_neighborFinset _ _).mpr ha,by omega,by omega⟩⟩
    unfold excess
    split_ifs; omega
  have he : via G a y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨ha,_,hsy⟩ := mem_filter.mp hs
    have := edge_dist hc ((G.mem_neighborFinset _ _).mp ha) y
    omega
  unfold excess
  rw [he,card_empty]
  split_ifs; omega

theorem three (hc : Chemical G) (a : Fin n) :
    (ball G a 3).card + (∑ y, excess G a y) ≤
    G.degree a + 1 + 4 * (∑ s ∈ G.neighborFinset a, (G.degree s - 1)) := by
  have h := sum_congr (s₁ := (univ : Finset (Fin n))) rfl
    (fun y _ => how_many hc.1 a y)
  rw [sum_add_distrib,sum_add_distrib,← card_filter,← card_filter] at h
  change (ball G a 3).card + _ = (ball G a 1).card + _ at h
  rw [h,one hc.1]
  apply Nat.add_le_add_left
  simp only [via,card_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro s hs
  rw [← card_filter]
  exact branch hc ((G.mem_neighborFinset _ _).mp hs)

theorem cap (hc : Chemical G) (a : Fin n) :
    (ball G a 3).card ≤ 1 + 13 * G.degree a := by
  have h : (∑ s ∈ G.neighborFinset a, (G.degree s - 1)) ≤
      ∑ _ ∈ G.neighborFinset a, 3 := by
    apply sum_le_sum
    intro s _
    have := hc.2 s
    omega
  rw [sum_const,smul_eq_mul,card_neighborFinset_eq_degree] at h
  have := three hc a
  omega

theorem at_neighbor (hc : Chemical G) (hoa : G.Adj o a) :
    (ball G a 3).card + (∑ y, excess G a y) ≤
      G.degree a + 1 + 4 * ((G.degree o - 1) + (G.degree a - 1)*3) := by
  apply (three hc a).trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have hm := (G.mem_neighborFinset _ _).mpr hoa.symm
  rw [←add_sum_erase _ _ hm]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _ ∈ (G.neighborFinset a).erase o, 3 := by
      apply sum_le_sum
      intro s _
      have := hc.2 s
      omega
    _ = _ := by rw [sum_const, smul_eq_mul, card_erase_of_mem hm,card_neighborFinset_eq_degree]

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

noncomputable def misses (G : SimpleGraph (Fin n)) (a t : Fin n) :=
  (G.neighborFinset a).filter (fun s => 3 < G.dist t s)
noncomputable def side (G : SimpleGraph (Fin n)) (o a : Fin n) :=
  univ.filter (fun t => G.dist o t ≤ 3 ∧ 3 ≤ G.dist a t)

/-- Nearby directions from a towards t have to pass through a neighbour y of t.
Multiple directions using the same y cost excess at y. -/
theorem cross (hc : Chemical G) (da : G.degree a = 4) (hat : 3 ≤ G.dist a t) :
    (misses G t a).card ≤
      (misses G a t).card + ∑ y ∈ G.neighborFinset t, excess G a y := by
  let reach := fun (u v : Fin n) =>
    (G.neighborFinset u).filter fun w => G.dist v w ≤ 3
  have account (u v : Fin n) : (reach u v).card + (misses G u v).card = G.degree u := by
    simpa only [reach,misses,not_le,card_neighborFinset_eq_degree] using
      card_filter_add_card_filter_not (s := G.neighborFinset u) (fun w => G.dist v w ≤ 3)
  have incl : reach a t ⊆ (G.neighborFinset t).biUnion (via G a) := by
    intro s hs
    obtain ⟨has,hts⟩ := mem_filter.mp hs
    have e := (G.mem_neighborFinset _ _).mp has
    have hne : t ≠ s := by
      rintro rfl
      rw [dist_eq_one_iff_adj.mpr e] at hat
      omega
    obtain ⟨y,hy,h⟩ := first hc.1 hne
    have h1 := edge_dist hc.1 hy a
    rw [dist_comm (u := t),dist_comm (u := y)] at h1
    exact mem_biUnion.mpr ⟨y,(G.mem_neighborFinset _ _).mpr hy,
      mem_filter.mpr ⟨has,by omega,by rw [dist_comm];omega⟩⟩
  have count : (reach a t).card ≤ (reach t a).card +
      ∑ y ∈ G.neighborFinset t, excess G a y := by
    apply ((card_le_card incl).trans card_biUnion_le).trans
    unfold reach
    rw [card_filter,← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have h := how_many hc.1 a y
    omega
  have q := account t a
  have u := account a t
  have := hc.2 t
  omega

theorem pay (hc : Chemical G) (o a y : Fin n) :
    ((G.neighborFinset y).filter (fun t => t ∈ side G o a)).card * excess G a y ≤
      3 * excess G a y := by
  by_cases e : excess G a y = 0
  · simp [e]
  have he : 0 < (via G a y).card := by unfold excess at e; omega
  obtain ⟨s,hs⟩ := card_pos.mp he
  obtain ⟨has,h1,h2⟩ := mem_filter.mp hs
  have h3 := edge_dist hc.1 ((G.mem_neighborFinset _ _).mp has) y
  have hya : y ≠ a := by rintro rfl; simp at h1
  obtain ⟨z,hyz,hz⟩ := first hc.1 hya
  rw [dist_comm (u := z), dist_comm (u := y)] at hz
  apply Nat.mul_le_mul_right
  have sub : (G.neighborFinset y).filter (fun t => t ∈ side G o a) ⊆
      (G.neighborFinset y).erase z := by
    intro t ht
    obtain ⟨ht,hs⟩ := mem_filter.mp ht
    have hat := (mem_filter.mp hs).2.2
    apply mem_erase.mpr
    exact ⟨by rintro rfl; omega,ht⟩
  apply (card_le_card sub).trans
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hyz),card_neighborFinset_eq_degree]
  have := hc.2 y
  omega

theorem sum_side (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (f : Fin n → Fin n → ℕ) :
    (∑ t ∈ U, ∑ y ∈ G.neighborFinset t, f t y) =
      ∑ y, ∑ t ∈ (G.neighborFinset y).filter (· ∈ U), f t y := by
  have h := flip G (fun t y => if t ∈ U then f t y else 0)
  simpa only [sum_filter, ← ite_sum_zero, ← sum_filter, filter_mem_eq_inter,
    univ_inter] using h

theorem crossing (hc : Chemical G) (da : G.degree a = 4) (ho : G.Adj o a) :
    (away G a 3).card ≤ (away G o 4).card +
      (∑ t ∈ side G o a, (misses G a t).card) + 3 * ∑ y, excess G a y := by
  let U := side G o a
  have low : (away G a 3).card ≤ (away G o 4).card +
      ∑ t ∈ U, (misses G t a).card := by
    have incl : away G a 3 ⊆ away G o 4 ∪ U.biUnion (fun t => misses G t a) := by
      intro y hy
      have hay := (mem_filter.mp hy).2
      by_cases h : 4 < G.dist o y
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      have hyo : y ≠ o := by
        rintro rfl
        rw [dist_eq_one_iff_adj.mpr ho.symm] at hay
        omega
      obtain ⟨t,he,ht⟩ := first hc.1 hyo
      have ha := edge_dist hc.1 he a
      rw [dist_comm (u := y),dist_comm (u := t)] at ha
      rw [dist_comm (u := t),dist_comm (u := y)] at ht
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩,
        mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hay⟩⟩)
    exact (card_le_card incl).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have mid := sum_le_sum (s := U) (fun t ht => cross hc da (mem_filter.mp ht).2.2)
  rw [sum_add_distrib] at mid
  have high : (∑ t ∈ U, ∑ y ∈ G.neighborFinset t, excess G a y) ≤ 3 * ∑ y, excess G a y := by
    rw [sum_side G U (fun _ y => excess G a y),mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [sum_const,smul_eq_mul]
    exact pay hc o a y
  change (away G a 3).card ≤ (away G o 4).card + (∑ t ∈ U, (misses G a t).card) + _
  omega

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

/-- Charge a pair in one direction only. -/
theorem twice (G : SimpleGraph (Fin n)) (k : ℕ) (f : Fin n → Finset (Fin n))
    (ok : ∀ i j, j ∈ f i → k < G.dist i j ∧ i ∉ f j) :
    2 * (∑ i, (f i).card) ≤ ∑ i, (away G i k).card := by
  let c := fun i j => if j ∈ f i then 1 else 0
  have ev (i : Fin n) : (f i).card = ∑ j, c i j := by
    unfold c
    rw [← card_filter]
    simp
  have eq : (∑ i, ∑ j, c j i) = ∑ i, ∑ j, c i j := sum_comm
  simp_rw [ev]
  rw [two_mul]
  nth_rw 2 [←eq]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold away
  rw [← sum_add_distrib,card_filter]
  refine sum_le_sum fun j _ => ?_
  unfold c
  by_cases h : j ∈ f i
  · obtain ⟨ha,hb⟩ := ok i j h
    simp [ha,hb,h]
  by_cases h' : i ∈ f j
  · obtain ⟨ha,_⟩ := ok j i h'
    rw [dist_comm] at ha
    simp [ha,h',h]
  simp [h,h']

theorem pile (G : SimpleGraph (Fin n)) (k : ℕ) (A : Finset (Fin n))
    (hA : ∀ i ∈ A, ∀ j ∈ A, G.dist i j ≤ k) :
    2 * (∑ i ∈ A, (away G i k).card) ≤ ∑ i, (away G i k).card := by
  let f := fun i => if i ∈ A then away G i k else ∅
  have ok : ∀ i j, j ∈ f i → k < G.dist i j ∧ i ∉ f j := by
    intro i j hij
    unfold f at *
    split at hij
    · rename_i hi
      have hd := (mem_filter.mp hij).2
      have hj : j ∉ A := fun hj => (not_lt_of_ge (hA i hi j hj)) hd
      exact ⟨hd,by simp [hj]⟩
    · simp at hij
  simpa only [f, apply_ite Finset.card,card_empty, ← sum_filter,filter_mem_eq_inter,
    univ_inter] using twice G k f ok

theorem more (G : SimpleGraph (Fin n)) (A U : Finset (Fin n)) (a : Fin n)
    (hA : ∀ i ∈ A, ∀ j ∈ A, G.dist i j ≤ 3)
    (sep : ∀ i ∈ U, i ∉ A)
    (hn : ∀ i ∈ U, ¬ G.Adj a i)
    (hx : ∀ i ∈ U, ∀ j ∈ A, G.Adj a j → G.dist i j ≤ 3) :
    2 * ((∑ i ∈ A, (away G i 3).card) + ∑ i ∈ U, (misses G a i).card) ≤
      ∑ i, (away G i 3).card := by
  let f := fun i => if i ∈ A then away G i 3 else if i ∈ U then misses G a i else ∅
  have close (i : Fin n) (hi : i ∈ U) (j : Fin n) (hj : j ∈ misses G a i) :
      3 < G.dist i j ∧ G.Adj a j ∧ j ∉ A ∧ j ∉ U := by
    obtain ⟨hj,hd⟩ := mem_filter.mp hj
    have he := (G.mem_neighborFinset _ _).mp hj
    exact ⟨hd,he, fun hm => (not_lt_of_ge (hx i hi j hm he)) hd,fun hu => hn j hu he⟩
  have ok : ∀ i j, j ∈ f i → 3 < G.dist i j ∧ i ∉ f j := by
    intro i j hij
    unfold f at *
    split at hij
    · rename_i hi
      have hd := (mem_filter.mp hij).2
      have hj : j ∉ A := fun hj => (not_lt_of_ge (hA i hi j hj)) hd
      refine ⟨hd,?_⟩
      rw [if_neg hj]
      split
      · rename_i hu
        exact fun hm => (close j hu i hm).2.2.1 hi
      · simp
    · split at hij
      · rename_i hi
        obtain ⟨hd,_,hj,hj'⟩ := close i hi j hij
        exact ⟨hd,by simp [hj,hj']⟩
      · simp at hij
  have eq : (∑ i, (f i).card) =
      (∑ i ∈ A, (away G i 3).card) + ∑ i ∈ U, (misses G a i).card := by
    have per (i : Fin n) : (f i).card =
        (if i ∈ A then (away G i 3).card else 0) +
        (if i ∈ U then (misses G a i).card else 0) := by
      by_cases hu : i ∈ U
      · simp [f,hu,sep i hu]
      by_cases ha : i ∈ A <;> simp [f,hu,ha]
    simp_rw [per]
    rw [sum_add_distrib,←sum_filter,←sum_filter]
    simp
  rw [←eq]
  exact twice G 3 f ok

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

theorem choose_sides (ho : G.degree o = 2) :
    ∃ a b : Fin n, a ≠ b ∧ G.Adj o a ∧ G.Adj o b ∧
      (∀ s, G.Adj o s → s = a ∨ s = b) ∧
      (ball G b 3).card ≤ (ball G a 3).card := by
  have he : (G.neighborFinset o).card = 2 := by rw [card_neighborFinset_eq_degree,ho]
  obtain ⟨a,b,hab,eq⟩ := card_eq_two.mp he
  have hf (s) : G.Adj o s ↔ s = a ∨ s = b := by
    rw [← G.mem_neighborFinset,eq,mem_insert,mem_singleton]
  have ha := (hf a).mpr (.inl rfl)
  have hb := (hf b).mpr (.inr rfl)
  rcases le_total (ball G b 3).card (ball G a 3).card with h|h
  · exact ⟨a,b,hab,ha,hb,fun s => (hf s).mp,h⟩
  · exact ⟨b,a,hab.symm,hb,ha,fun s hs => ((hf s).mp hs).symm,h⟩

theorem additional (hc : G.Connected) (hab : a ≠ b) (ha : G.Adj o a)
    (hb : G.Adj o b) (ho : ∀ z, G.Adj o z → z = a ∨ z = b) :
    2 * ((away G o 3).card + ((away G a 3).card + (away G b 3).card) +
          ∑ i ∈ side G o a, (misses G a i).card) ≤ ∑ i, (away G i 3).card := by
  let A : Finset (Fin n) := {o,a,b}
  have near (i : Fin n) (hi : i ∈ A) : G.dist o i ≤ 1 := by
    simp only [A,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · simp
    · exact (dist_eq_one_iff_adj.mpr ha).le
    · exact (dist_eq_one_iff_adj.mpr hb).le
  have close (i) (hi : i ∈ A) (j) (hj : j ∈ A) : G.dist i j ≤ 2 := by
    have ht := hc.dist_triangle (u := i) (v := o) (w := j)
    rw [dist_comm (u := i) (v := o)] at ht
    have h1 := near i hi
    have h2 := near j hj
    omega
  have sep (i) (hi : i ∈ side G o a) : i ∉ A := by
    intro ht
    have := close a (by simp [A]) i ht
    have := (mem_filter.mp hi).2.2
    omega
  have hn (i) (hi : i ∈ side G o a) : ¬ G.Adj a i := by
    intro h
    have hx := (mem_filter.mp hi).2.2
    rw [dist_eq_one_iff_adj.mpr h] at hx
    omega
  have hx (i) (hi : i ∈ side G o a) (j) (hj : j ∈ A) (hadj : G.Adj a j) :
      G.dist i j ≤ 3 := by
    obtain ⟨hoi,hai⟩ := (mem_filter.mp hi).2
    rw [dist_comm]
    simp only [A,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact hoi
    · exact (hadj.ne rfl).elim
    · have hne : o ≠ i := by
        intro h
        exact sep i hi (by rw [←h];simp [A])
      obtain ⟨z,hz,hd⟩ := first hc hne
      rcases ho z hz with rfl|rfl <;> omega
  have res := more G A (side G o a) a
    (fun i hi j hj => (close i hi j hj).trans (by decide)) sep hn hx
  have no : o ∉ ({a,b} : Finset (Fin n)) := by simp [ha.ne,hb.ne]
  unfold A at res
  rw [sum_insert no,sum_insert (by simpa using hab : a ∉ ({b} : Finset (Fin n))),sum_singleton] at res
  exact res

theorem one_far (hc : Chemical G) (ho : G.degree o = 2)
    (hr : ∀ w, w ≠ o → G.degree w = 4) :
    2 * (n - 27 + 3 * (n - 45)) ≤
      (∑ i, (away G i 3).card) + ∑ i, (away G i 4).card := by
  obtain ⟨a,b,hab,ha,hb,hh,ord⟩ := choose_sides ho
  have da := hr a ha.ne.symm
  have db := hr b hb.ne.symm
  have h1 := at_neighbor hc ha
  have h0 := cap hc o
  have ht := total G o 3
  have hta := total G a 3
  have htb := total G b 3
  have h2 := crossing hc da ha
  have h3 := additional hc.1 hab ha hb hh
  have h4 := pile G 4 {o} (by
    intro i hi j hj
    rw [mem_singleton.mp hi,mem_singleton.mp hj]
    simp)
  rw [sum_singleton] at h4
  omega

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

noncomputable def far (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  ∑ i, (away G i k).card
noncomputable def cost (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ i, ∑ j, G.dist i j

theorem layers (hc : G.Connected) (x : Fin n) :
    2*n + (away G x 2).card + (away G x 3).card + (away G x 4).card ≤
      (∑ y, G.dist x y) + (G.degree x + 1) + 1 := by
  have aux (y : Fin n) :
      2 + (if 2 < G.dist x y then 1 else 0) + (if 3 < G.dist x y then 1 else 0) +
      (if 4 < G.dist x y then 1 else 0) ≤
      G.dist x y + (if G.dist x y ≤ 1 then 1 else 0) + (if x = y then 1 else 0) := by
    have hxy := hc.dist_eq_zero_iff (u := x) (v := y)
    split_ifs <;> omega
  have h := sum_le_sum (s := univ) fun y _ => aux y
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ←card_filter] at h
  have eq : (univ.filter (fun y => x = y)).card = 1 := by
    have he : univ.filter (fun y => x = y) = ({x} : Finset (Fin n)) := by ext y; simp [eq_comm]
    rw [he,card_singleton]
  rw [eq,mul_comm n] at h
  rw [←one hc x]
  exact h

theorem lower (hc : G.Connected) (deg : (∑ i, G.degree i) + 2 = 4*n) :
    2*n*n + 2 + far G 2 + far G 3 + far G 4 ≤ cost G + 6*n := by
  have h := sum_le_sum (s := univ) fun i _ => layers hc i
  simp only [sum_add_distrib, sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_one] at h
  rw [mul_comm n (2*n)] at h
  unfold cost far
  omega

theorem second (hc : G.Connected) (x : Fin n) :
    (ball G x 2).card ≤ 1 + ∑ s ∈ G.neighborFinset x, G.degree s := by
  let C := fun s => (ball G s 1).erase x
  have incl : ball G x 2 ⊆ insert x ((G.neighborFinset x).biUnion C) := by
    intro y hy
    by_cases hxy : x = y
    · exact mem_insert.mpr (.inl hxy.symm)
    obtain ⟨s,hs,h⟩ := first hc hxy
    have hd := (mem_filter.mp hy).2
    exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨s,(G.mem_neighborFinset _ _).mpr hs,
      mem_erase.mpr ⟨Ne.symm hxy,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩⟩))
  have he (s : Fin n) (hs : s ∈ G.neighborFinset x) : (C s).card = G.degree s := by
    have hm : x ∈ ball G s 1 := mem_filter.mpr ⟨mem_univ _,
      (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hs).symm).le⟩
    unfold C
    rw [card_erase_of_mem hm,one hc]
    omega
  rw [add_comm 1,← sum_congr rfl he]
  exact (card_le_card incl).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_biUnion_le _))

theorem second_adj (hc : Chemical G) (ha : G.Adj x y) :
    (ball G x 2).card ≤ 1 + (G.degree y + (G.degree x - 1) * 4) := by
  apply (second hc.1 x).trans
  apply Nat.add_le_add_left
  have hm := (G.mem_neighborFinset _ _).mpr ha
  rw [←add_sum_erase _ _ hm]
  apply Nat.add_le_add_left
  have h := sum_le_sum (s := (G.neighborFinset x).erase y) (fun i _ => hc.2 i)
  rwa [sum_const, smul_eq_mul, card_erase_of_mem hm,card_neighborFinset_eq_degree] at h

theorem first_cost (hc : G.Connected) (deg : (∑ i, G.degree i) + 2 = 4*n)
    (k : ℕ) (sq : (∑ i, G.degree i * G.degree i) + k = 16*n) :
    3*n*n + (2 + k) + far G 3 + far G 4 ≤ cost G + 23*n := by
  have h := sum_le_sum (s := univ) fun i _ => second hc i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
    flip G (fun _ y => G.degree y)] at h
  simp only [sum_const,smul_eq_mul,card_neighborFinset_eq_degree] at h
  have ht := sum_congr (s₁ := univ) rfl (fun i _ => total G i 2)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at ht
  have lo := lower hc deg
  rw [Nat.mul_assoc] at lo ⊢
  unfold far at lo ⊢
  omega

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

/-- A breadth-first upper count. A step returning to the first layer
has no capacity. A step to the second layer pays the actual degree. -/
noncomputable def weight (G : SimpleGraph (Fin n)) (x z : Fin n) :=
  if G.dist x z = 2 then G.degree z else 0
noncomputable def budget (G : SimpleGraph (Fin n)) (x s : Fin n) :=
  ∑ z ∈ (G.neighborFinset s).erase x, weight G x z

theorem depth (hc : G.Connected) (x : Fin n) :
    (ball G x 3).card ≤ G.degree x + 1 + ∑ s ∈ G.neighborFinset x, budget G x s := by
  let P := fun s z => if G.dist x z = 2 then (ball G z 1).erase s else ∅
  let C := fun s => ((G.neighborFinset s).erase x).biUnion (P s)
  have sub : ball G x 3 ⊆ ball G x 1 ∪ (G.neighborFinset x).biUnion C := by
    intro y hy
    have d := (mem_filter.mp hy).2
    by_cases hxy : G.dist x y ≤ 1
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hxy⟩)
    have hne : x ≠ y := by rintro rfl; simp at hxy
    obtain ⟨s,hs,hsy⟩ := first hc hne
    have hy : s ≠ y := by rintro rfl; rw [dist_self] at hsy;omega
    obtain ⟨z,hz,hzy⟩ := first hc hy
    have d2 : G.dist x z = 2 := by
      have h1 := edge_dist hc hs z
      have h2 := hc.dist_triangle (u := x) (v := z) (w := y)
      rw [dist_eq_one_iff_adj.mpr hz] at h1
      omega
    have hzx : z ≠ x := by rintro rfl; simp at d2
    refine mem_union_right _ (mem_biUnion.mpr ⟨s,(G.mem_neighborFinset _ _).mpr hs,
      mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨hzx,(G.mem_neighborFinset _ _).mpr hz⟩,?_⟩⟩)
    unfold P
    rw [if_pos d2]
    exact mem_erase.mpr ⟨hy.symm,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  rw [one hc]
  refine Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum ?_)) _
  intro s _
  unfold C budget
  apply card_biUnion_le.trans
  refine sum_le_sum fun z hz => ?_
  have he := (G.mem_neighborFinset _ _).mp (mem_erase.mp hz).2
  unfold P weight
  split
  · have hm : s ∈ ball G z 1 :=
      mem_filter.mpr ⟨mem_univ _,(dist_eq_one_iff_adj.mpr he.symm).le⟩
    rw [card_erase_of_mem hm,one hc]
    omega
  · simp

theorem limit (hc : Chemical G) (h : G.Adj x s) :
    budget G x s ≤ (G.degree s - 1)*4 := by
  have bound (z : Fin n) : weight G x z ≤ 4 := by
    unfold weight
    split
    · exact hc.2 z
    · decide
  have c := sum_le_sum (s := (G.neighborFinset s).erase x) fun z _ => bound z
  rw [sum_const,smul_eq_mul,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h.symm),
    card_neighborFinset_eq_degree] at c
  exact c

theorem limit_at (hc : Chemical G) (h : G.Adj x s) (g : G.Adj s z) (ne : z ≠ x) :
    budget G x s ≤ weight G x z + (G.degree s - 2)*4 := by
  have hz := mem_erase.mpr ⟨ne,(G.mem_neighborFinset _ _).mpr g⟩
  unfold budget
  rw [←add_sum_erase _ _ hz]
  apply Nat.add_le_add_left
  have c : (∑ i ∈ ((G.neighborFinset s).erase x).erase z, weight G x i) ≤
      ∑ _ ∈ ((G.neighborFinset s).erase x).erase z, 4 := by
    apply sum_le_sum
    intro i _
    unfold weight
    split
    · exact hc.2 i
    · decide
  rw [sum_const,smul_eq_mul,card_erase_of_mem hz,
    card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h.symm),card_neighborFinset_eq_degree] at c
  exact c

theorem budget_rows (hc : Chemical G) (h : G.Adj x s) :
    (ball G x 3).card ≤ G.degree x + 1 + (budget G x s + (G.degree x-1)*12) := by
  apply (depth hc.1 x).trans
  apply Nat.add_le_add_left
  have hm := (G.mem_neighborFinset _ _).mpr h
  rw [←add_sum_erase _ _ hm]
  apply Nat.add_le_add_left
  have c : (∑ z ∈ (G.neighborFinset x).erase s, budget G x z) ≤
      ∑ _ ∈ (G.neighborFinset x).erase s, 12 := by
    refine sum_le_sum fun z hz => ?_
    have h' := limit hc ((G.mem_neighborFinset _ _).mp (mem_erase.mp hz).2)
    have := hc.2 z
    omega
  rwa [sum_const,smul_eq_mul,card_erase_of_mem hm,card_neighborFinset_eq_degree] at c

theorem stem (hc : Chemical G) (h : G.Adj x a) (g : G.Adj a b)
    (da : G.degree a = 3) (db : G.degree b = 3) (ne : b ≠ x) :
    (ball G x 3).card ≤ 48 := by
  have c := budget_rows hc h
  have w := limit_at hc h g ne
  have hb : weight G x b ≤ 3 := by unfold weight;split <;>omega
  have := hc.2 x
  omega

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

theorem triangle (hc : Chemical G) (h : G.Adj a b) (ha : G.degree a = 3)
    (hb : G.degree b = 3) (hx : G.Adj a x) (hy : G.Adj b x) :
    (ball G a 3).card ≤ 28 := by
  have hm := (G.mem_neighborFinset _ _).mpr h
  have he := mem_erase.mpr ⟨hy.ne.symm,(G.mem_neighborFinset _ _).mpr hx⟩
  have c := depth hc.1 a
  rw [←add_sum_erase _ _ hm,←add_sum_erase _ _ he] at c
  have x1 := limit_at hc h hy hx.ne.symm
  have x2 := limit_at hc hx hy.symm h.ne.symm
  have dx := hc.2 x
  have e (v) (hv : G.Adj a v) : weight G a v = 0 := by
    unfold weight
    rw [dist_eq_one_iff_adj.mpr hv]
    simp
  rw [e x hx] at x1
  rw [e b h] at x2
  have bound : (∑ z ∈ ((G.neighborFinset a).erase b).erase x, budget G a z) ≤
      ∑ _ ∈ ((G.neighborFinset a).erase b).erase x, 12 := by
    refine sum_le_sum fun z hz => ?_
    have h' := limit hc ((G.mem_neighborFinset _ _).mp (mem_erase.mp (mem_erase.mp hz).2).2)
    have := hc.2 z
    omega
  rw [sum_const,smul_eq_mul,card_erase_of_mem he,card_erase_of_mem hm,
    card_neighborFinset_eq_degree] at bound
  omega

theorem global_far (hc : Chemical G) :
    n * (n - 53) ≤ far G 3 := by
  have f (x : Fin n) : n - 53 ≤ (away G x 3).card := by
    have := cap hc x
    have := hc.2 x
    have := total G x 3
    omega
  have lo := sum_le_sum (s := univ) fun x _ => f x
  rwa [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at lo

theorem group_count (hc : Chemical G) (h : G.Adj a b) (ha : G.degree a = 3)
    (hb : G.degree b = 3) :
    let D := G.neighborFinset a ∪ G.neighborFinset b
    2 * ((away G a 3).card + (away G b 3).card + (D.card - 2)*(n-48)) ≤ far G 3 := by
  intro D
  have ha' : a ∈ D := mem_union_right _ ((G.mem_neighborFinset _ _).mpr h.symm)
  have hb' : b ∈ D.erase a := mem_erase.mpr
    ⟨h.ne.symm,mem_union_left _ ((G.mem_neighborFinset _ _).mpr h)⟩
  have near (x) (hx : x ∈ D) : G.Adj x a ∨ G.Adj x b :=
    (mem_union.mp hx).imp (fun u => ((G.mem_neighborFinset _ _).mp u).symm)
      (fun u => ((G.mem_neighborFinset _ _).mp u).symm)
  have close (x) (hx : x ∈ D) (y) (hy : y ∈ D) : G.dist x y ≤ 3 := by
    have aux (i j : Fin n) (hij : G.Adj i j) (hxi : G.Adj x i)
        (hy' : G.Adj y i ∨ G.Adj y j) : G.dist x y ≤ 3 := by
      have tx := edge_dist hc.1 hxi y
      have tij := edge_dist hc.1 hij y
      rcases hy' with hi|hj
      · rw [dist_eq_one_iff_adj.mpr hi.symm] at tx; omega
      · rw [dist_eq_one_iff_adj.mpr hj.symm] at tij;omega
    exact (near x hx).elim
      (fun dx => aux a b h dx (near y hy)) (fun dx => aux b a h.symm dx (near y hy).symm)
  have bound := pile G 3 D close
  rw [←add_sum_erase _ _ ha',←add_sum_erase _ _ hb'] at bound
  have pt (x : Fin n) (hx : x ∈ (D.erase a).erase b) :
      n - 48 ≤ (away G x 3).card := by
    obtain ⟨xb,hx⟩ := mem_erase.mp hx
    obtain ⟨xa,hx⟩ := mem_erase.mp hx
    have hw := total G x 3
    rcases near x hx with ya | yb
    · have := stem hc ya h ha hb xb.symm
      omega
    · have := stem hc yb h.symm hb ha xa.symm
      omega
  have rest := sum_le_sum pt
  rw [sum_const,smul_eq_mul,card_erase_of_mem hb',card_erase_of_mem ha'] at rest
  change (D.card-2)*(n-48) ≤ _ at rest
  unfold far
  omega


theorem four_stems (hc : Chemical G) (h : G.Adj a b) (ha : G.degree a = 3)
    (hb : G.degree b = 3) :
    2 * (2*(n-36)+4*(n-48)) ≤ far G 3 := by
  by_cases hn : 56 ≤ n
  · apply le_trans _ (global_far hc)
    have hv := Nat.mul_le_mul_right (n - 53) hn
    omega
  let D := G.neighborFinset a ∪ G.neighborFinset b
  have base : 2 * ((away G a 3).card + (away G b 3).card +
      (D.card - 2)*(n-48)) ≤ far G 3 := group_count hc h ha hb
  have hta := total G a 3
  have htb := total G b 3
  have da := at_neighbor hc h
  have db := at_neighbor hc h.symm
  by_cases common : ∃ x, G.Adj a x ∧ G.Adj b x
  · obtain ⟨x,hx,hy⟩ := common
    have low := triangle hc h ha hb hx hy
    have low' := triangle hc h.symm hb ha hy hx
    have sub : insert a (G.neighborFinset a) ⊆ D := by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr h.symm)
      · exact mem_union_left _ hi
    have c := card_le_card sub
    rw [card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,ha] at c
    have := Nat.mul_le_mul_right (n-48) (show 2 ≤ D.card-2 by omega)
    omega
  · have disj : Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
      apply Finset.disjoint_left.mpr
      exact fun x hx hy => common ⟨x,(G.mem_neighborFinset _ _).mp hx,(G.mem_neighborFinset _ _).mp hy⟩
    have hd : D.card = 6 := by
      unfold D
      rw [card_union_of_disjoint disj,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,ha,hb]
    rw [hd] at base
    omega

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

theorem sum_deg (hc : Chemical G) (hd : (∑ v, (4 - G.degree v)) = 2) :
    (∑ v, G.degree v) + 2 = 4*n := by
  have line (i) : G.degree i + (4 - G.degree i) = 4 := Nat.add_sub_of_le (hc.2 i)
  have h := sum_congr (s₁ := univ) rfl fun i _ => line i
  rw [sum_add_distrib,hd,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_comm n] at h
  exact h

theorem single_sq (ho : G.degree o = 2) (hr : ∀ w, w ≠ o → G.degree w = 4) :
    (∑ i, G.degree i * G.degree i) + 12 = 16*n := by
  have line (i) : G.degree i * G.degree i + (if o = i then 12 else 0) = 16 := by
    by_cases e : o = i
    · subst i; rw [ho];norm_num
    rw [hr i (Ne.symm e),if_neg e]
  have h := sum_congr (s₁ := univ) rfl fun i _ => line i
  simpa only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin,mul_comm n] using h

theorem pair_sq (hab : G.Adj a b) (ha : G.degree a = 3) (hb : G.degree b = 3)
    (hr : ∀ w, w ≠ a → w ≠ b → G.degree w = 4) :
    (∑ i, G.degree i * G.degree i) + 14 = 16*n := by
  have line (i) : G.degree i * G.degree i + (if a = i then 7 else 0)
      + (if b = i then 7 else 0) = 16 := by
    by_cases e : a = i
    · subst i; simp [ha,hab.ne.symm]
    by_cases f : b = i
    · subst i; simp [hb,hab.ne]
    rw [hr i (Ne.symm e) (Ne.symm f),if_neg e,if_neg f]
  have h := sum_congr (s₁ := univ) rfl fun i _ => line i
  simpa only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin,mul_comm n,Nat.add_assoc] using h

theorem small_far (hc : Chemical G) (ha : G.degree a + G.degree b = 6)
    (hab : G.Adj a b) : 2 * (2*n - 24) ≤ far G 2 := by
  have sum := pile G 2 {a,b} (by
    intro i hi j hj
    simp only [mem_insert,mem_singleton] at hi hj
    have d := dist_eq_one_iff_adj.mpr hab
    have d' := dist_eq_one_iff_adj.mpr hab.symm
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp_all only [dist_self] <;> omega)
  rw [sum_pair hab.ne] at sum
  have sa := second_adj hc hab
  have sb := second_adj hc hab.symm
  have la := hc.2 a
  have lb := hc.2 b
  have ta := total G a 2
  have tb := total G b 2
  unfold far
  omega

end Shells

namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

def singleBound (n : ℕ) : ℕ := n*(3*n-23)/2 + 7 + (n-27) + 3*(n-45)
def pairBound (n : ℕ) : ℕ := n*(3*n-23)/2 + 8 + 2*(n-36) + 4*(n-48)
def smallBound (n : ℕ) : ℕ := n*(n-3)+1+(2*n-24)

theorem algebra (hn : 18 ≤ n) :
    n*(3*n-23) + 23*n = 3*n*n := by
  have h := Nat.sub_add_cancel (show 23 ≤ 3*n by omega)
  calc
    _ = n*((3*n-23)+23) := by ring
    _ = _ := by rw [h]; ring

theorem small (hn : 5 ≤ n) (hc : Chemical G) (hd : (∑ i, G.degree i) + 2 = 4*n)
    (hs : G.degree a + G.degree b = 6) (hab : G.Adj a b) :
    smallBound n ≤ wiener G := by
  have lo := lower hc.1 hd
  have hs := small_far hc hs hab
  have eq : 2*(n*(n-3)) + 6*n = 2*n*n := by
    have t := Nat.sub_add_cancel (show 3 ≤ n by omega)
    calc
      _ = 2*n*((n-3)+3) := by ring
      _ = _ := by rw [t]
  change smallBound n ≤ cost G / 2
  unfold smallBound
  omega

theorem single (hn : 18 ≤ n) (hc : Chemical G) (hd : (∑ i, G.degree i) + 2 = 4*n)
    (ho : G.degree o = 2) (hr : ∀ w, w ≠ o → G.degree w = 4) :
    singleBound n ≤ wiener G := by
  have lo := first_cost hc.1 hd 12 (single_sq ho hr)
  have long : 2*(n-27+3*(n-45)) ≤ far G 3 + far G 4 := one_far hc ho hr
  have eq := algebra hn
  change singleBound n ≤ cost G / 2
  unfold singleBound
  omega

theorem pair (hn : 18 ≤ n) (hc : Chemical G) (hd : (∑ i, G.degree i) + 2 = 4*n)
    (ha : G.degree a = 3) (hb : G.degree b = 3) (hab : G.Adj a b)
    (hr : ∀ w, w ≠ a → w ≠ b → G.degree w = 4) :
    pairBound n ≤ wiener G := by
  have lo := first_cost hc.1 hd 14 (pair_sq hab ha hb hr)
  have long := four_stems hc hab ha hb
  have eq := algebra hn
  change pairBound n ≤ cost G / 2
  unfold pairBound
  omega

end Shells


namespace Shells
open SimpleGraph Finset Classical
open OMA.S_chemical_graph_minimum_wiener_index_four_regular
variable {n : ℕ} {G : SimpleGraph (Fin n)} {a b o s t x y z : Fin n}

theorem classify (hc : Chemical G)
    (cl : ∀ a b, G.degree a < 4 → G.degree b < 4 → a ≠ b → G.Adj a b)
    (hd : (∑ i, (4 - G.degree i)) = 2) :
    (∃ o, G.degree o = 2 ∧ ∀ w, w ≠ o → G.degree w = 4) ∨
    (∃ a b, G.Adj a b ∧ G.degree a = 3 ∧ G.degree b = 3 ∧
      ∀ w, w ≠ a → w ≠ b → G.degree w = 4) := by
  let d := fun i => 4 - G.degree i
  have pos (S : Finset (Fin n)) (h : 0 < ∑ i ∈ S, d i) : ∃ i ∈ S, 0 < d i := by
    by_contra! he
    have := sum_eq_zero (s := S) (f := d) fun i hi => Nat.eq_zero_of_le_zero (he i hi)
    omega
  have zero (S : Finset (Fin n)) (h : (∑ i ∈ S, d i) = 0) (i) (hi : i ∈ S) :
      G.degree i = 4 := by
    have b := (single_le_sum (f := d) (fun j _ => Nat.zero_le (d j)) hi).trans h.le
    unfold d at b
    have := hc.2 i
    omega
  change (∑ i, d i) = 2 at hd
  obtain ⟨a,ha,pa⟩ := pos univ (by omega)
  rw [←add_sum_erase _ _ ha] at hd
  by_cases h : (∑ i ∈ univ.erase a, d i) = 0
  · refine .inl ⟨a,?_,fun w hw => zero _ h w (mem_erase.mpr ⟨hw,mem_univ _⟩)⟩
    have e : d a = 2 := by omega
    unfold d at e
    omega
  obtain ⟨b,hb,pb⟩ := pos (univ.erase a) (by omega)
  rw [←add_sum_erase _ _ hb] at hd
  have rest : (∑ i ∈ (univ.erase a).erase b, d i) = 0 := by omega
  have da : d a = 1 := by omega
  have db : d b = 1 := by omega
  unfold d at da db
  refine .inr ⟨a,b,cl a b (by omega) (by omega) (mem_erase.mp hb).1.symm,by omega,
    by omega,?_⟩
  exact fun w wa wb => zero _ rest w (mem_erase.mpr ⟨wb,mem_erase.mpr ⟨wa,mem_univ _⟩⟩)

end Shells

open OMA.S_chemical_graph_minimum_wiener_index_four_regular
theorem OMA.graphBounds : OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R2.H1 := by
  classical
  intro n hn G hc cl hd
  have deg := Shells.sum_deg hc hd
  rcases Shells.classify hc cl hd with ⟨o,ho,hr⟩|⟨a,b,e,da,db,hr⟩
  · refine .inl ⟨⟨o,ho,hr⟩,?_⟩
    split
    · obtain ⟨a,b,_,ha,_⟩ := Shells.choose_sides ho
      exact Shells.small hn hc deg (by rw [ho,hr a ha.ne.symm]) ha
    · exact Shells.single (by omega) hc deg ho hr
  · refine .inr ⟨⟨a,b,e,da,db,hr⟩,?_⟩
    split
    · exact Shells.small hn hc deg (by rw [da,db]) e
    · exact Shells.pair (by omega) hc deg da db e hr
-- Credit: @bigdog69-lab
/- Explicit comparison graphs. The routing verifier is adapted from
our earlier proof on the same problem through order 45.
For 5–36 and 42–45 the graphs come from our search.
For 37–41 the graphs are those of Prizmic, arXiv 2612.04745, Appendix B.
https://github.com/markprizmic1-source/preprints/tree/8be7cc79b53e0168f269490ba7957081f962e8a2/transmission-minimal-regular/data
For 46, 47, 49 the graphs are from Wangchaohong Ke, Zenodo 10.5281/zenodo.25626203.
https://github.com/aaddbda/kst-4reg-wiener-frontier-lean/blob/e28ef2bd28eae033fca37d1bf8463b4e582af116/receipts/kst_hits_45_60.json
Only their mathematical adjacency data are used. Each graph here has
a freshly computed routing certificate. The comparison is strict.
-/
namespace CarbonNext

def tot : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => tot n f + f n

abbrev Table := Nat → Nat → Nat
def deg (n : Nat) (g : Table) (x : Nat) := tot n (fun y => if g x y = 1 then 1 else 0)
def total (n : Nat) (g : Table) := tot n (fun x => tot n (g x))
end CarbonNext
namespace CarbonNext
open scoped BigOperators

theorem sumFin {n : ℕ} (f : Nat → Nat) : (∑ i : Fin n, f i.val) = tot n f := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [tot]
  | succ n ih => rw [Finset.sum_range_succ, ih, tot]

end CarbonNext

namespace CarbonNext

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

end CarbonNext
namespace UpperBridgeNext

open OMA.S_chemical_graph_minimum_wiener_index_four_regular
open scoped BigOperators
open Classical

variable {n : ℕ} {g : CarbonNext.Table}

private theorem pathBound (r : CarbonNext.Route n g) (H : SimpleGraph (Fin n))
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

private theorem degreeBound (r : CarbonNext.Route n g) (H : SimpleGraph (Fin n))
    (ha : ∀ u v, H.Adj u v ↔ g u.val v.val = 1)
    (x : Fin n) [Fintype (H.neighborSet x)] : H.degree x ≤ 4 := by
  have hf : H.neighborFinset x = Finset.univ.filter (fun y : Fin n => g x.val y.val = 1) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter, ha, and_iff_right (Finset.mem_univ y)]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hf, Finset.card_eq_sum_ones, Finset.sum_filter]
  have h := CarbonNext.sumFin (n := n) (fun j => if g x.val j = 1 then 1 else 0)
  exact Nat.le_trans (Nat.le_of_eq h) (r.cap x.val x.isLt)

/-- A valid table with two units of slack in the ordered sum supplies a
strict Wiener comparison in the project's unordered convention. -/
theorem below {b : ℕ} (hn : 0 < n) (h : CarbonNext.Below n b) :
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
  · have bound : (∑ x, ∑ y, H.dist x y) ≤ CarbonNext.total n g := by
      calc
        _ ≤ ∑ x : Fin n, ∑ y : Fin n, g x.val y.val :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => (paths x y).2
        _ = ∑ x : Fin n, CarbonNext.tot n (g x.val) :=
          Finset.sum_congr rfl fun x _ => CarbonNext.sumFin (n := n) (g x.val)
        _ = CarbonNext.total n g := CarbonNext.sumFin (n := n) (fun i => CarbonNext.tot n (g i))
    unfold wiener
    omega

end UpperBridgeNext

namespace CarbonNext

def cap (n : ℕ) : ℕ :=
  if n ≤ 17 then n*(n-3) + 1 + (2*n-24)
  else if n ≤ 46 then
    min (n*(3*n-23)/2 + 7 + (n-27) + 3*(n-45))
      (n*(3*n-23)/2 + 8 + 2*(n-36))
  else n*(3*n-23)/2 + 7 + (n-27) + 3*(n-45)

-- 5 vertices. Total for unordered pairs 10.
set_option maxHeartbeats 8000000 in
theorem win5 : Below 5 (2 * cap 5) :=
  ofBound (code := 0x30201000400020100040300010004030200000403020100) (by decide +kernel)

-- 6 vertices. Total for unordered pairs 18.
set_option maxHeartbeats 8000000 in
theorem win6 : Below 6 (2 * cap 6) :=
  ofBound (code := 0x403400100050003024000050400020141400403000100054003020000050441020100) (by decide +kernel)

-- 7 vertices. Total for unordered pairs 28.
set_option maxHeartbeats 8000000 in
theorem win7 : Below 7 (2 * cap 7) :=
  ofBound (code := 0x50441400100060004034040000605000302424241050400020141404004030001000640420302000006054241020100) (by decide +kernel)

-- 8 vertices. Total for unordered pairs 40.
set_option maxHeartbeats 8000000 in
theorem win8 : Below 8 (2 * cap 8) :=
  ofBound (code := 0x60545414001000700050444404000070600040343434645060500030242424144050400020141404043040300010007404342030200000706464241020100) (by decide +kernel)

-- 9 vertices. Total for unordered pairs 54.
set_option maxHeartbeats 8000000 in
theorem win9 : Below 9 (2 * cap 9) :=
  ofBound (code := 0x706464641400100080006054545404000080700050444444847460706000403434347464506050003024242414544050400020141404044430403000100084048434203020000080747474241020100) (by decide +kernel)

-- 10 vertices. Total for unordered pairs 70.
set_option maxHeartbeats 8000000 in
theorem win10 : Below 10 (2 * cap 10) :=
  ofBound (code := 0x80741440441440141090007404742420240000908000605454548464641400700054541400100444707060004034343460942454505000302434241424541050400020141440848404304030040000940460643430340000041084606464241020100) (by decide +kernel)

-- 11 vertices. Total for unordered pairs 88.
set_option maxHeartbeats 8000000 in
theorem win11 : Below 11 (2 * cap 11) :=
  ofBound (code := 0x43410745054303410141430008074040430343400041090044064404444101410a0944004244044202424945400842000545420240000a4044440600044446400043430807450500034348450a0944424244040002424941434107064643030001410a400842404048420200004109414906054549410100) (by decide +kernel)

-- 12 vertices. Total for unordered pairs 108.
set_option maxHeartbeats 8000000 in
theorem win12 : Below 12 (2 * cap 12) :=
  ofBound (code := 0x40094249424040490201004000430843484040034801000b4300080747474303484b4b420a09004606464249024a4a494309460006054303464545424847080700054247024545404047460706004047460100404043424342400003020100490a094907474704004444440b48480846064604440044440b0a4b4a45450504444400440b0a4b4a4545050444444400) (by decide +kernel)

-- 13 vertices. Total for unordered pairs 130.
set_option maxHeartbeats 8000000 in
theorem win13 : Below 13 (2 * cap 13) :=
  ofBound (code := 0x450a4542424305430302454a45000a450844480504444845440c0b000940494949404c4c400045450a0046070605474647454a420b40460042064b404202400042444909420041410442020141434849090841004143034301410c0b49094b4141004b4c4c0141430b40474007434b00034340000c444c464242064c04000246440c484c470807434c4303004748454540454007060540464700004a440a4a084141410444480100) (by decide +kernel)

-- 14 vertices. Total for unordered pairs 154.
set_option maxHeartbeats 8000000 in
theorem win14 : Below 14 (2 * cap 14) :=
  ofBound (code := 0x444446094607064704474644474400444509454542050442024442444400400908404848044840440046454000414540060541414001000d0c0b41004b4d4d4c41414c014b46450b454b004306054b0343434b0d4540404d43004d054d034043000d42480a4d084d00484d42024a42470c480a4c080748004c474c4a470d0c0b41414b4d4d4c00414c014b4742484141080742474100020142460c40404c4340064c4c030043004444440a0943434a4a040343004a47420b0a4b4b0742474b42024a00) (by decide +kernel)

-- 15 vertices. Total for unordered pairs 180.
set_option maxHeartbeats 8000000 in
theorem win15 : Below 15 (2 * cap 15) :=
  ofBound (code := 0xd0c450a4a454a4c054d4a4c454c0e00404047444707444e04404744000e4000404e424642064e46400242004540400049090848480549404945000e474e4900094707434e49034743434a44420b0a004b42444b044a02424b4547460b474b00070605464647454b4a0d42480a42080048484d4a02424d4c440c4843440848004804034c43430e4e4e0b4e4b08484800414141014b4d0d46494909464d0641004141014d4a4040400a4a464a064141004101004c470c49470947074c41414100014c4544424543424542430504030200434c0d0c0b434b4b4d434b4d034c4300) (by decide +kernel)

-- 16 vertices. Total for unordered pairs 210.
set_option maxHeartbeats 8000000 in
theorem win16 : Below 16 (2 * cap 16) :=
  ofBound (code := 0x494c0c0b4b094c494c434b03434943490045484448090845440504454849444c45000c4140414c454c0540404101000f480d004f484f0846064d464f464d4d0f44414f000a414a4a4481044f4101444b4840480b0047080747474040484b000f0e414f4147004e0747474e4f4101814c0e4c0c4a0a4e004a424e4e4202424a494545464a0a094a000605464546494a4c444c0c444747420700470442024244430e0d4d8347474e0747004e03434d434b0e40460b404e4e46064e0040464b000f45404f4f404f4245420540000242004348414641484108460643460300014349490d4d0b4b094249424d4b4202004d43440d4d440a834a4a44430403434d00) (by decide +kernel)

-- 17 vertices. Total for unordered pairs 247.
set_option maxHeartbeats 8000000 in
theorem win17 : Below 17 (2 * cap 17) :=
  ofBound (code := 0xf0e810c4c4f4c414c4181414e4e014f10000e4a504a0a80404080404a4e4e5000100f004350824f4282434342420302504f834a4300494a0a09084343834a0349484810505049000b4b0949074b4b47474950474c4a854a0c000a4c854c06054a464546454f0f4f0d4b0b004d4d444b4b044d44444f4c82420d0c4c4d00084c8242424d0248484140800d49804d0900404140414d4901004c4043430c4c444c400043400403444400418143434b0b4b81414300054103450145804042804b0b4b42404006004246024600414a424a474a0a424107414200470201474e4e0e0d47464d4d4d07064647004e46474e4e0e494945440949444505044e00444510505048504644480844064604464400484f0f4f4847454f48080745054747454800) (by decide +kernel)

-- 18 vertices. Total for unordered pairs 283.
set_option maxHeartbeats 8000000 in
theorem win18 : Below 18 (2 * cap 18) :=
  ofBound (code := 0x4e430e4740434743400780474e034e40004e000f0e4f4a410a4a814a4f414e4f4e0141431000500d464350434d4d064646034d5083111050004242425084445144840451025051474f0f42004242474808074f47484f028248404a46424200420a4a404a0646468002400043414342424200814344814441040302014147105050470c89000949074c4789494c504c434a4383484a430a0008454505480383454840804d440d40444909004d444904494d4000114a4d510d4a850a454d00450585514d4551844f0f444f0c444c4544450005044f4c454c4741468147464147094907060046498101414e4e460e48460b864808860646004b4b4b48114f0f514f890b490949514f494b004b4b514e4e4d0e0d0c0b4c8b4d4d4c8b4b4b004b4c4010505080400b5045404545054b4b4b000011418151480c414c4808514c4148514c0100) (by decide +kernel)

-- 19 vertices. Total for unordered pairs 323.
set_option maxHeartbeats 8000000 in
theorem win19 : Below 19 (2 * cap 19) :=
  ofBound (code := 0x114147818148474848080741414751510151120043424040428080435252404243030252004143004a4a0d4d4d0a434a814141430381014d47424a004a8242470a464a070642478202464680404a4a004044450a804a44400504444545008040108040000c0b504b4c4b404b4c504c500048424d42440d004d484808448242044402824d47854d47450d4d00850949074905474945454d4888100f0e5048880048084f4f4e4e504f504e48434346834b480b4800084b064b430383464612524a4a4a4c0c490a09005249894c494c52891252840f444b440b4f4b52004f4b04444f52844140410f404080494f09494f004180494f0100414241420e4b420b4e4b814b41004e8102014e474343470e4c0c474e434c07834e00034c834e511110844450444950094944498404005150515111850f454c0c454f854c4f4f054c510045511252104645508545504652520605855045004651114d460e0d4d4d4e468686064e4e51514600) (by decide +kernel)

-- 20 vertices. Total for unordered pairs 370.
set_option maxHeartbeats 8000000 in
theorem win20 : Below 20 (2 * cap 20) :=
  ofBound (code := 0x464d4d46460d4147474741070681818141014d46008043464640404840800880064843034348004d82004d0f490d494f420982494f824f4202424d4d434d004b0e0d830b834e4b4b4e4e430343834d4646114b004651440b84514b4b0644044451848446464910460050495045094549060545508585851340111051500040504051805353808050515300414049804449400081400941498044044441010047484f100f50508700474708074f484f508748874740428082454040470047450780054542024200478c114e510e510c47470087074e4e4c8c514c4c4112814b4b4581410b4581004b52054552410152138a494b4b4953490b0a094b00534a898a4a534a13124f4e0f0e538e4f8e4e5253004e4f528f53528848844e440e8a44480a4e084a4e0004444a484a8c434f430f45830c4f454c45854f050003434c4c82124210445050445042825282524404000242524143114351835141810a51414a814a430300014a134842828288530c48424c085353484c4202004c4d124d4d8c8a0d0c8a0a4c524a524a4c524a4c00) (by decide +kernel)

-- 21 vertices. Total for unordered pairs 420.
set_option maxHeartbeats 8000000 in
theorem win21 : Below 21 (2 * cap 21) :=
  ofBound (code := 0x4b124243438243520b4b82824b524252030282424b00814949414940800b4b09404b4141808040010014860044464c4c440c5444844c460684045454468442494400490f49444f82440982848442044f024f4243494649004349434883480908460686830383464843414c1143004c430c8181514c814141510351018185494c49494c00470c4745094c07470585874545854340444443434700804744804007478004034080005288124f480f0e880088484e084e524e524f884f481413548a8793474787000a534a07474a4a545453534b4b444448844544480b0084084b8405048445454890138e1110510e8e4e538e00504e504e515051535380404c80104c4c400c4a0a500080504a4a504080004b4b468d46860e0d4e0b4b4e8600064e4d4d8b464d5241128110414747524781505007004152508101814241814281410e824e4a0a4e4a4e41004a81020142528a12118a518a0d524a0a514a4d524a004d518a4d148d544f100f8d0d4f548d50504d508f4d00544f4d1440541180514540805445514080850551540045008513464f460f45864f53455385460605854f450053421382424882820d48534853084d88424d4d025300) (by decide +kernel)

-- 22 vertices. Total for unordered pairs 473.
set_option maxHeartbeats 8000000 in
theorem win22 : Below 22 (2 * cap 22) :=
  ofBound (code := 0x1413534a4141535453410a5481548a81814a81014a1500554d478787470d4989550949074787498d4d554d155500128e524e0e520c4c554c4e4e8c8c8c528c554c534d1300501043530d5383438d508d834383034d504d4a478750001082474282420a8250074782424a02504a4181521211004148528141514808518848815251019141814e438141000e83814143444e4e444304034401835347135347480f008753888748080747484f4f874f8754145212425282920040424054925440804252028200534913538089895340000b40094980404b49804b4b0041814c8142414181420c00814c45824505424502014c1555554311514383404080008083514043800351550054144c8884484448540c4c8c0008544448048444844c89494e5050104e0e8949458509004e4505494585508554144e8e11514e0e54868651544e0006464686518e46804780804785444740404540444507000504454484008386834383484348834b0b43480846060046034b4b468949898242820f4f424942820949460646004f024f464a8a52124a520f4f5285450a85458545054f00854f4a8b4d8b4d115144840d4b0b51448451444b0484004b4d1555555050100f4f8b4b0b558b508f8b4b4f4f4b008b4a4d4c4d4a8a86860d0c4c0a4c86460646464a4d8a00) (by decide +kernel)

-- 23 vertices. Total for unordered pairs 529.
set_option maxHeartbeats 8000000 in
theorem win23 : Below 23 (2 * cap 23) :=
  ofBound (code := 0x434413534646538444538343838344068604034346834300818141814949414883484309088341488303430149448000844b40804e0e448b0b40404b44804e04804b4e00168f8f00128c4c0f4f8c0c52524f8c4f564c56564c528f53414b1300818153414a530b0a814b8b41818a4a4b014a46804085800046474580458040404507060547804746004649894c86460049860d0c8c4d094d86064c4d864c464953494e13534749000e87538789098907874e4787474e498141144f4145810f00854554814f454f41055481850154444844844a841084840050480a5008445048044a84884a538282135345105345500042825045425005824202858582481452128282825448420052880842924854420252544343405212404d80800d835200404d8080804d034352008f15404f8040100f4f5050804000554f508080558f55008d154b854b454d85450d450b4d55008585054d554b55854482444f8211820f4f444242824f820051510442028f5116418156411110814150508181508151005156569001518c484e4c88114c4e0e480c4888880851510088884c4e51168d14568d474d47540d87544d874d0756870056479454161582564a828282954a42420a5555425682560002554a43434b4c4b474c4787830c0b43834b07834c470300838346154e521246464e0e86865252555586064e86559200868a4914894a114949544a89540a0989515151544a8a8900) (by decide +kernel)

-- 24 vertices. Total for unordered pairs 588.
set_option maxHeartbeats 8000000 in
theorem win24 : Below 24 (2 * cap 24) :=
  ofBound (code := 0x818114418141814454818141440944495449048949015482001595554b4848558242820b4b42088255824842024b8286160046138686530f864f46568686564606534f8656534f17864600804e8640400e4e468e86578046064e5740805700415515810081411055458181414545505055058190850150874b874e87008347830e4e430b4b478707474e8b03434b4341488181418100484d4d0d0c414c8108884c81484c4d01888048534013474800408080808788470807475348408053004455154055804d40004d0d808444844480558404404d8400548d851445124d854d000d855245458d52540585524d855482424f4e8e4e118f0f0e0051828e4251828e4e4f4202514f8683464686431183838351004a0a835146064a4a0343514341165681411241818a52814a000a8156528a4a4a52560192444b8484454b4c844445840c0b004544854c05044c854b841742825745478247824542828245008207470557420257824416568450901110449151515644840050908404905651504986464650128610865289465286095000064989524989505455151455474c4755548c0c874c47870700878c4c878c544989534e134e8a538a0e4e4a4a0a098a4989004a8949538e17484f57888a48480f8a4f4a4a0a5708888a4a008a88574f8042804080124c404052420c524c4280524c828000028c004916568389434d834d4d0d43568309564983498903008943174b5357134b1153918b51510b4b57518b9153578b8b009354834f14504383100f544f43838383505054904f03439000) (by decide +kernel)

-- 25 vertices. Total for unordered pairs 650.
set_option maxHeartbeats 8000000 in
theorem win25 : Below 25 (2 * cap 25) :=
  ofBound (code := 0x178280804b4b4057808b42400b5780424b8280574002420018004450848a508a108a4a844a580a4a4484445004845884588144004141858147454547814547848144074405048141018581504100414950491043838183894909438181508103410143818641410086121152864646865286515251068146814101514b898b4989004b49890f4f0d4d0b49098b4b4d4f8d4f4d89894b508850144b005410888b88900b908b084b545048484854884080474914495400898047804047490980075480874080540057174515528512920045858545525755528592055755925585838545438e13838345000e5345534e53434e4e058303838343874a478a464f86478a0f00464a470a4a8607064f464f86868742828282461382868c5346000c534c534286064c468202424c404a4580804d854045454a0d00800a4a80804d0585404d85001858479252131247525347539300875352078787879258875857178c4989499749574e0e4c0c890009974e4e4c57898c894c8a4a91155113911155534a534a530a0095518a8a8a55935551424444435282128352438342825284830084448304030242434b8b1691514b4b118b4e0e8b8e0b4e518b004e56568e8b565184444494144d5454844e0e0d4d8d4e8d444e008404844d548d8c501650904f508c100f4f4c0c8f4c8c8f568c00564f8c564c5717168846864886578646468688579708560656004848568840808815804f4840550f4f80408080550880884f480048550018584141414d488181888d0d4d588d8108814d8148480001584282161514825454559594428282955542565456565502008218588c43518383118343834c0c584c5143518c4c8303588300) (by decide +kernel)

-- 26 vertices. Total for unordered pairs 715.
set_option maxHeartbeats 8000000 in
theorem win26 : Below 26 (2 * cap 26) :=
  ofBound (code := 0x838c43468546854c838545430c464c458345060543034c838384001784155795125555959584849244445252558404445757528218004158144258819454418142415442815481815881020182438141008881134881485341438341488308815381430353018346185886009046581110505150514690915086068658868686518757178a8f004f478a4f0f4f874a470a874a0787474a8a57578746824216464f0096824f0f4f864246824256860682825602568287185848584788004048878040804748400807874758808087004c558c8e158c8c4000554e0e400c804c408080554e80804c4e008d558f48154f4f4855000f4f0d884d488d0888558f884d8f884d8e905453501413904e10000e508e8e548e5054534e9490534e8e45814141514f4f85114f0f008151418f4581458105858181015143808b43508b83404010508000800b8340504b4b804303804b0019824282514a428a118a82519100990a424a8a59594a590282514681414146474647814d81410d86008787810706478d4d81014d4c445448841488484c48548c840c94004408548c8404444c888445444282808242404080824540428044008045820504440282008a528a16504a56128a105090504a900a8a005290924a568a56524552548b8b148b12858b54454b850b544552004b058585854b5219558b53158b138b5555538b4b590b9993934b00599559534b8b1987878e8e4789474e8e4e0e8759478709870759004959494e4943185843584a835889838a89434a830a094a898349000349834919448416848456848d4d8d960d594d4444568d5959040084564d4c5717538c5713894c935389890c934c098c89534949890057498b5717168b57568b4e8b4e0e4b8e0b968e564b4b4e965657008b8952898d51928912114d8d510d514d890952528d49494d498d00) (by decide +kernel)

-- 27 vertices. Total for unordered pairs 783.
set_option maxHeartbeats 8000000 in
theorem win27 : Below 27 (2 * cap 27) :=
  ofBound (code := 0x51528e8e8f8f5212114e0f0e8f5152914e4e918e8e4f4f4f8e5151004d8d4747478b4b114b8b8b0d510b8d878b07874d4d4b878751524d004949941452128d898d490d89528d0989548d4d4d5492895484844900494c8913534c844449440c9353094c894484048453898c8947494900474781898141814945858145094507810585854101418247874c47004742824c464286860c8646874c07068646820242828047189847470080584080438358804340584307808083038040005292521782428a00128a8242928a57520a578a824a4a578202424a1a4b185398935813005a4b5a5a58930b53588b8b8b93934b538b931a19804c804c40805a00805a5a590c59408c4c5980808c808040004e4b8b86414681814b8100810e86860b464e4e810681464b4101411a838344824243425a5a82005a44824382844382448304030242821a904949498888895a5a105a0088485088090889504889489050908419184445845884585984448500845945584559440504848485855151971788158857911188884888008888570855554857485591515219529290904352125910435059830090904359508383038350838080805345464013534046868545808600854580060546805340004e96181716965857588e4e8e0e58578e96004e568e56578e9656964e83834c454c4385834c4e430e450c43454e008385058303838583991954951615149594599594965955599456940055569554555654848484448a158a4a8a8a1044504455500a848a55004a048455504a884d4d881688884a8a888888480d48880a5608564a004d488a564a4f4d4d178d468d578d8d460f860d578646578d86064d004f4f86864f4b54888888148b4b884b0f4888480b888808548b484f004f8b544f959353411581135381410f818f558153818f5555814f4f0001418080808216424042824010425096805040569056505682800200005151548a4181144a8a114181818a51810a818a544a4a8a54410100) (by decide +kernel)

-- 28 vertices. Total for unordered pairs 854.
set_option maxHeartbeats 8000000 in
theorem win28 : Below 28 (2 * cap 28) :=
  ofBound (code := 0x50824848415042418848108282508142814108818181824202018850001918981650599659961059905056995690589096969858905658941a005a545a4f148f12525a0f8f52924f4f8f92928f525494549a8f481a5a00485a40808888485a8040804380838008804383400343880048885448008585141345488893938545538845085385055485545388411a5a5a8100819a418a4a5a4a8a8c0c810a41814c4a4c8a4c81019a50504f4089890080898980100f4050894f4f098080494940808f49004259198217998400575944825982848242849757448257044202824441818b9717418157008787814b4b47470b81415707815747874b01878d591991458585598500114d594d0d458d5145514d8505518599858d48885248484a8444841200884a8452848a0a8a08444a5204888488441b1a5a5a9b5a159a8d4d8d00554d0d8d8d95555b4d8d8d8d9a5b5b558b5919958b4a15594b594a55004b8b8a0b0a558a8b4a958a8a4b8a558b808b408b8640804b4d804d4b000d860b4646804d068640464b86005050528e87875087471252108e0e00474e8e8e90074e5247878e874e83568543451685834745858796834700835645830743054703435683428f4f82538f4f42138e8f820f0e4e82004f8e82534e93824202534e91564f8691164f8f8f51118f0f4686564f0046519106865146865686418185864541158541458555554685458146008181060595468101551b589118179198575751115b919891979751970091915751585b5b588d8c8484534c8444134d444d934d0d0c53848c84008c4c044c84534483838a43894a498389894a894a0e4e434e0a09838300498a0343494e898c528c174c4957571252898989520c978909574c49008c4c8c49899180544054874014475111808040474780518051078087008054870042588218824c8642828c86828246860c424646584c064c82000282581b83544354838b144b94945b4b4b8b430b83835b8343835403005b831b569696531649931389965b898993565356095b53494993895b0089955884188498154484844455550e4e844e845558444e950458849500) (by decide +kernel)

-- 29 vertices. Total for unordered pairs 928.
set_option maxHeartbeats 8000000 in
theorem win29 : Below 29 (2 * cap 29) :=
  ofBound (code := 0x935353438483845013905310444383834483448390435004039050909a001a825a9a1682525a1252825656424292965a925682429696029252531b005318495b8998135b538989989b588958098993939349585b49895385530086178557851393534597864685468557574506058646458586435a1a83008a834a4c5a8c8a834c43830c830a5a834a438a83034c4a8a89894919890088158859888889554855954855090895595949889549488e1b5b87878e004f4e875b47870f0e8f4f87478f4e078e474f4e5b878e8f8d8a574a174f008f978d8a8a0f8f0d4f8d0a57574a4d8a4f8a4d4a4d50528c904c8e4e8c00901252104c0e8c0c8e8c904e8e8e508c4e4c50521c5a1a195a599199910051115c9c9c999a51915a915159595c5c999a91911b5b9194805b801451001154945440545180804051809191945b400053525353878b4787521312008787878b920b478b4b074b474b8b8787521c85814581818581145c548500945481549c4141814585055c5c450141445684954c5516154c848c84840056550c4455448456848c04844c8495435683834348168814835488545600835448838808564394830394884886428246825582158086408080558000424655804082064286460240008f425882188f4f4f14985494540f5442008f588f948282424f5802948244918446864884848851511184444846840091440851068604468684488187588718554715818781474155875558870041810795478158870141445a1a575a178457815a818441449781844441005781848104849a01418b8097578e174e574e8b404b808b0e408e0b8057008b4b974b4e80400085568a454a85164a855151114556568585510a8a91008505918a454a8a438d83194359834d83598b4b838b430d830b838b4b8b00594b034d8d4d50428219825947825059824710828742428747909907590090900250821c89498989494f4f8f5c8b4b5c0f8b8b4f0b89094b8b4b9c005c8f49891c8e584618864e864e5c8e865c8e0e46584658984e8e06865c00869886851b5b454c855b4d4c855b85454c8c0d0c8d859b8d454d058c8c00854d508049894a498a4a50894080108980408a800a09404a8050498a800000815281888148884d52921252418d480d8d48414108814d8181884d0100) (by decide +kernel)

-- 30 vertices. Total for unordered pairs 1005.
set_option maxHeartbeats 8000000 in
theorem win30 : Below 30 (2 * cap 30) :=
  ofBound (code := 0x8484864d4986844649468986868d440d4d89460984440689044d8444498000804c4b808180414b8b404b8180814c0c0b40404181804c4181800100878a004a475187478a91514f114f0f87878a510a8a8a074a87474f8f874a8a4c4a005797178c57488a8a8a8c88884c0c880a88088a4a4c884857484a4d4b4757008b1747574b87874b9787870d4d0b878b8b078d87474d57878b4989518282004282504951421110504289905189098991895082820290499595991a194200821599824282558242595a595a825a5955958282025582878547854785870085451312534552538545858785850753054792528752464186575750178600814690861050818681814686418106504181570181494b8b484b498845850085854b45858885450b880908858905884889484946915186915186164691005611868e0e86965146868e5606564e4e4e868680404f808242421682805600824f0f428f808040408f568056824f028000934b1b9b4b188b53934b139300585b538b8b0b5b588b5b538b9393588b8b95854f85951855451545854f58000f8f8545858f5885855505954f58558f83921b8383509052508383125b10004343839b5b90435b905083035283524484838282424253828313425382430043839393824344539304030244821d4c834c199d598c9983838399834343000c598c5d43595d4c5d0383838c4d1c9a1a4d855a45854585859c45858d0d005c5a855a858d058d4d9a5c5c941c5194195159919914519c11919191595c009154545991549994915c5c46401b1a9a805a80468046405b865b86865a8000405a5b069a869a8080001d4080809418988098149840585880985d80544000549d5d545d945880008141831a83945a944114838394814343435a545a5400818154410383018144841b99199b5916849656565b965b445996595b848400845604848444961d8a4a4a95935553159d138a53558a535d8a930a5d8a8a00935d9393554a8c4c904c8c508c1650145656901050964c0c548c5454569000968c908c8c1d414781478e814741814e878781870e5d8181875d41075d87004e4e01814d884f484d8e888e88484e4f8e4f0f0e0d4d888888088d8d884e004e488f8e9292575718175257984e125858520e8e979792588e8e8e924e4e008e52441c8448849555841548849c9c558844845c5c888408445588044884005c491c4a4a9c498a528a498a1289895292895c5c0a09898a4a898992525c00) (by decide +kernel)

-- 31 vertices. Total for unordered pairs 1085.
set_option maxHeartbeats 8000000 in
theorem win31 : Below 31 (2 * cap 31) :=
  ofBound (code := 0x8e5a1b1a194e5a5b8e4e595a8e999b0e5b59598e9a998e9a4e998e5b8e8e8500858f80804040504585409080100f454f4550854f808080058f50854f005a8900561a9a895a161595955a95564995898995550955494955969689569a1e8d56005e5e968216968d4d8d82564d5e0d428282828d824282424d02568d1e971c5e005e92175c5c92921257929c5e92929e975c5252579c9752979c571e8b9e5e5e008c938b8b8b138c8b4b935e530c0b4b8c534c8b4c4b8b4c8b534e40818180800040418e4e40478080410e8047818e478007804e41878101005a405a861a8040009a8651405a1180808080868646465180068051914680005b501c1b5c90419c005c909b90811041815b9b50905c9c819b9041505b018185451c9c5c8585885c004a48484885854588454a0a5c08854a058888859c854e838a83838a4e51834a0083431143830e438e4a0a8a51834a4e51038a8e8e5940884d801940408d4888004848804d800d5959888d08808080884d8d80005a835a831a87475a8348434800484383834347838347080787878803878787949788845784841784481448480084845488844454970888578804544444578b1d5656834b969d168b43834383005d83438b0b4b9683838b5d4b038b565d8d1d494d898d418941898d4d89815d00810d898189098d49495d414d81015d1e45855e5e5e189498451498945485850094459454988558940594548558585b4f8f1b83538f935b9343134383430f83009383834f53838f8f8f035b4f535945854287194782824585594782858545820059824785074205428702828559508a8499198484504a4a59904410848a9059000a8a84994a8a04504444908b8b5586864b94468b15148b94544b865494860b0046558606554b54468b869c4f1c865c8747465c5c868f47868f0f874f47864600870706878687464f86929355935253925195155113121192939153929155920052915551529191538c89498c524c18898989928c1292924958890c8c89095200494c8c524c58588289494257828917824a4a9789578a498a82424a0a098a490082428a0282574e1d558c8e4c4e9d95154e8c8c8e5d5d0e9d0c8c558c554c8c008c8e4c8e5d82818142914b4151418b518b91114b418181420b4b8151814282008b0201818d50904d528d92925092144d1254104d540d9250548d5252949090008d8d8d5b8c861b864c84465b86848c8c4484848c5b0c444646844c064c049b004486964f5656968418841696848f9844560f584f8444844f8458848f048f440058931d9793575318179893971393575d5d5853939397975358575d9793975800) (by decide +kernel)

-- 32 vertices. Total for unordered pairs 1168.
set_option maxHeartbeats 8000000 in
theorem win32 : Below 32 (2 * cap 32) :=
  ofBound (code := 0x1e1d9d9152519e5e9e919d9e1211925291515e5d5d9d9d5291925d5e5191921f005f83839f434317438c834c5f5f8c97839f0c9783574c4c83578c03578c831f5f004a4b4b4a8b848484448b5f5f8a84848a840b0a4b449f8b44048a8b4a848a894a0089894a8949168a5649908a1090508a89490a098a5056898a56894a5082824b8b004b821842984282588b4298988b82480b884b08828b82485802485852924b864b004e868b4692864612864e520e46860b8b4b8b52064e8b868b868e51434a4a834e004383438a83838e114e8e0e51838a0a8a8a8e834e8a03514a8383439b801b9343008343804013808340408080535b83535b80538080035b9b005e1e85494285828200894282498542854545825e49890982828905455e0282858343941c83464343830054144686835c86834683865c5c949406945403948654828281814287818242540014874742478187414782418241078182549402015484964456809696408416150080809540408080848484964455564404565555008c4c89495846981849468c86008686898686460c4989094c4c06898c588986581f5f5f879a1a9a8f8f9a478787005f470f5a4f475a9f9a87075a4f8f9f87874f1f5f5f99428d1982428d42828d5f00994d590d9f82598282824d829f59024d8d87879c1c804e4e408e5c474080478e00400e80478e5c5c87078e4e808087870052858580805285404580804080124d4000450d92928d8585524d054580854d00998585509a1a1990459090859a5a5910450085905a598585505a05455985995051918181814651868f464181464f118f0f8600818641864181064f818651014f5e1e888748879e535e93478713479e478787880088885308075388485e8748875d891d491b1a9a5b49899b9d495a9b899a5a9a89005d095b9a5a895d9b5b9b9b5d991d1c819919999c5c41819c9d595c815941815d005c418181995d5981019c8b574b1c4b4b9c53175c979c138b975c978b93530b5c008b9353578b93579c93844c44811b9b815b848441444c8c818c8184410c5b418c004c8144048c5b0184524c92508c52908c8c9015554c1292105250920c92908c4c008c908c8c5555508d939a56931a8d5393168d56135a4d964d5a0d535a8d538d93008d96568d4d8d8457448e844e4e8f17848444974f8e4e0f0e4f84848457448e8e00048e57844f5d851d94488585884554541488859d85454585485d5d850888940500948548545e1e9956589619185e169656589e59969859965e985996989e56999600989958515791971b9b515b1795155597911195919151955b91575b55915795910055958a884a4a488d4a88958a1555888d4d8a4d8a0d48880a8a08554d88488a55008d8f989450588f90188f545414584f8f100f504f9098909094508f4f5458948f00) (by decide +kernel)

-- 33 vertices. Total for unordered pairs 1254.
set_option maxHeartbeats 8000000 in
theorem win33 : Below 33 (2 * cap 33) :=
  ofBound (code := 0x9b4649861b8989465b861589469b869b8689895b8695095549068655555b4986970040575757408e45174e858e80978580400e459780858e4e8580054580804e0046400080824240484680824888464286424048828280828608880680808002880049579a0057571a5494175489149797895a9a898954899409944989975a8997495a935792570057971992179999591312539253979392525297595953979293529293205742575700828ca01782604c97428c428c97820c824c60828c60978c4c02a0828440401d9d90009d845d50445d808484104080508480445d809080440480509d00878848541c949400945c5448145c5c8787874847549c944708078887884788878846454696868685960085168556464b85564b5645960b858686850605458b864b855b1f9b1d1c1b5d5c9f009d9b5d5c5c9c9b9c5f9f5b9c9b5d9c9c9b5f9d9b5b9d5f984e8e5494905054188e008e1498908e10980e505458948e4e9058589094504e8e208448848860444884a088008383848484434883438344600843604404038888838c96991d594c5d19565d168c00998c8c568c56960c964c5d595996968c4c8c969d468f469c1c868f5c465c86869c005c11910f91518f4f5186868f0686914f86514f829c429c1c42825c4b5c828a8a5c004a424b8b824a0b0a8b829c828a4a8a024b8281819381538a8a8d8193818a8a134a004d53410d4a410a41814d534d4a8a8a0193828d425a82421a8d5682169a568d424d009a560d8282828d824d824d5a8d028d5a83404080538340834b808b4383134b5380008083430b8383804353808003804b00811f4881889f9648565f16485681814156810081964181410881885f888888015f8745908787905047458550858751901110878500878551478707850545475051855b9b9b548a1b8a54945b544314834a4a9443948300830a8383439b8a4a035b8a8381818f8152928f921892588f984f1241920f41818f00524181815858924f52014f84849284524c448c848c8c444c511211848c91510c520091848c9144044c5251842081a01d87605d47815d81605d8181418781414787418100810760879d47a0019d554e1e99599595198e8e4e155999998e8e950e99958e958e00595e8e55555e4e5e498d9949598389198d898d435983994d4d43890d438383095900894d83038d498320981ea053609e93189358609813935398539893a05893605ea0005898935e935e841f98849f9f448d185f5844988d844d4d985f0d8458448d844d580004848d8d5f5545955a8a8a1a95458585158a8a4a4a5a9585454a850a955585850500558a8a5a558f8f87874c8f478f8c8c154c4f8c87870f95470c4f4c4755078f8755008c874f5b9b1e90521b5092905b509b90921290109290505b52529b5e905e90909b00925e494e8e498b8989894b894e8989514b118e4b0e51910b51094e49898b91898b008b9e1f1e5a8f9e1a9e8f5f9a8f9a4f8f8f5a0f5f9a8f4f9a9a5e8f5e5f5a4f5e8f00) (by decide +kernel)

-- 34 vertices. Total for unordered pairs 1343.
set_option maxHeartbeats 8000000 in
theorem win34 : Below 34 (2 * cap 34) :=
  ofBound (code := 0x88481e1d5d85889d855e5e489e9d8585889e455d5d458585085e45059d889e4885810081578141978a8157174281978242814a81824a82970a8a41974a8a57410201424888008888881b1a505a9a50489b5a9a5b10905b5a9a885088089090885b8890488821579600618797974757171687478796965656a1a1974796876107a1615796569796218d8d61001c8c4d5c8d8ca18c8c4c8c5c8d9c8d0d0ca14d4d619c8c614c9c8c5c4c5d4181991d0051991981819181915981115951915d5d99819d4159519191418101918e841f848451005f918444918e44844e115f510e8e448e914e5f84514e048e8e91848d8d1f984d8d5f005318589f8d8d13539f5f988d0d53584d4d5f938d989358939893879050475c1c905300878750874713535c1087939053475087900790878793905c938b575a579a83971a8b0017834b835a43839a43835a970b978b834b8b4b570383438b5e20841e84a044589e18005e98448498849e848498445860849e5ea09804586060845e42501e9e8f8f90508f5e00824f82424f100f8290829e508f905e829e8f4f02824248804888808888888b4b8b80004980808088894949400b8009084b404b808840480087848447848744894784444f490084894f870f49494447890989078f87044f8f8f848c925a994c598c1a195a8c928c8c0012995992525a0c9999929a598c924c5252924c8e428e8293834e5353438242828313008382430e8e5383824e8393824e8e0302434286865b8f5c1c1b9b5c8f9b4f864f9c8f00860f5b868686468f9b8f06465b4f865c46964a1f568a595f5f199f8a169f9659968a00569f4a99990a8a5f594a8a9f96568a8a9683915691515183914383169414834311560083949483915483545191540356439145925b85859b1b8992859b92494952125b9b89004992458509858545055b525292855d4a5a9d1d5d891a8a5a8a8a49495a898a4a8949005d890a0989894a89899a8a8a895d8084841d5d44535384448040441353809384845d00808080808440800493409d0045989547858785584718588715478785858787459595008555550745058758959555862050904d86864d508d6050868d8da0461086860d8686004d90900646a0a06060468d8d8d944d8d4e4d948d949415148d4e8e8d540e0d8d554d0055548d4e548e8e955521411f6161415f5f8181819f15959f81815f81959595558155009595619f418101555e9e991e9959948b194b5e5e4b1459999459548b94940b99548b008b4b548b9e998b454a8a858051518a8a858a8040918080114a51454a40450a80808500058091408a0021868e6161864e8b8b4b8ba14b8b8e4e4686860e86860b464e614b06008e8b86a1468c575b574c8c1b8c8c5717948c144c8c5b9b545b8c0c9497549b548c9b00948c974c8141818f81418f588118584f814f52124f8f0f52989258818f418f8f928f005201929620965680a09292929260164096521280565652a040806080809640808052006000482048885c1c88835c436083488383435c8843839c9c836088089c9c88a003600088864295824c86868c8c958242158c4c4246828282860c554655559506464c82028200) (by decide +kernel)

-- 35 vertices. Total for unordered pairs 1435.
set_option maxHeartbeats 8000000 in
theorem win35 : Below 35 (2 * cap 35) :=
  ofBound (code := 0x9c5f1f1e5e1c9c5f5f5151915c5c9f9e119e5e91919c9c9c919c51915c91915e919f95004e8e8383551b83554e4383155b958e839b430e43959b4e8355838e8e83038e5b5b5f4e001f9f809f405f5f4e864686809f8686409f0e4086804e864646068e8e8080800022992000629962a01a19a09a9959a25959625a5a60a0999a999999a060a25a9a9a9960228fa262001d629d4f9d428f9d825d8f5d62420f825d82829d4f428f828f8f4f0282825e8d8d921e0054549e529e8d52921492128d8d5e920d5492528d944d8d92924d5e944d2255a26262540054a255a2a285151485856285858594544545455585950585959585949421408094545400808141a181611441948140a161405441a1819480808194618001005f8f5f1f4f8f9f90005f9044849f84848484100f848f4450444f848f9f84044f5090505f555f1f925255935f00939252159213129f9f9392925392525355939292929595539f514e4e8e4282914182810051818281418e1142820e9181414e81425182818e8e02018151439684838391834496510016838484561184438343445644838451568404039191839797468692528b8b8b528b170086928b12574b978686860b52864646064b5757864b865c21885988991c61991988a188005c59599c88a161a1489c99990888485c88614899a15c5b9b9c5d1d1c1b8c8c9b8c9d5c004c5d9c9b9d9b5d0c9b8c8c4c9d8c5c4c9b8c5b5b99819959898c89418919418c81594c005981814981890c4189094c4989494c89810181998a8a595d1d8a9d8a198a5616595d590096969d4a5d8a560a8a9696564a4a969d969d229787626287629897a2181757a2a287970098875847979797478707478757575858878280405a42808b401a9a428b4b82808b8b82005a8040820b8b8b4280804b5a80024b005e439a5a1e5e89831a899e4383839e499e835a008343898989099e4989495a035e898398212060988a8a618a8a188a8a61a1984a5898a100a08a8a0a8a9898604a4a61585860874340805d1d9d40809d874383835d875d47404380009d809d4787074787830380800094888884885454544453884484481413848484848494009344530888488404844853948581909090964541508141561685814156811085819081004545908556058596500150854e4e849252458e44524e4452858484128484840e924445004584858e0504848e858e858f878f4f8745934f538787858585138547850f85475345450087074705854f8f5387825546864282558c8255428646154c4c8682428282860c828c86004606954c95028282518d4686894d898d8989515146868d4986118d49860d8686890946000649914d86894d87882060888788a0a088875616488887564788876047485696470807008788874896605c8a8a9c898a1c8b89898a8a4b5c5c494a894b494a89890b0a099c4989004a898b4b8b978a8a5a9a8a8a8c1a8a8a17578c4c4c4a575a5a4a970c8a0a8a4c978c4a00578c8c9a8f218d8f4f4da1614fa1971757618d8f8d578d0f610d9797974fa14d8d8f57008fa14d5e8888901e5e889050881898884888889e58105e58904850989e08884890889e005850985b9893989b8b1b8b53188b4b935b138b584b93589b530b8b5393938b4b939b58005ba05b20608d4d9b1b50a0908d909b5b9b8d8d108d600d9b50a08d904d6090904d505b00) (by decide +kernel)

-- 36 vertices. Total for unordered pairs 1530.
set_option maxHeartbeats 8000000 in
theorem win36 : Below 36 (2 * cap 36) :=
  ofBound (code := 0x898a49951e959e95894a498a5e158a8a8a4a55895e95554a0a09895e5589898949899e8b009b41819b818b1b588b189b8b814b98818b5b815b8b4b0b4b588198415b81589801419185008d918d1d5d4591459d51858d9d855111854d850d4d8d5185854d5d05855d459d9149418f008189814f814848494f88814888818f880f814f8f818809088f41888189490141868686860056468697975393171646561397575757969786969396939306935353564686238e87a35600874e4e87a387961663568747878e870e47879663639607968e8e47568e4e868321864683001c9c8383438686465c438361865c5c61869ca1839c4306618303a146868e8e5d4f8f4e1d004e94949d4f549d149d8e8f8e0f0e4f8f54948f548e5d8e8e5d948e4e8e2245a2904e854e005045625085508e858e85108e0e8590628585858e900585a245624e9058924890929888500048185088504888125210889092908888580852908892589888524a854548538a8588454800888a858a4813884a858885858a4a0a850893930553534588934922834983834383621a83009a89899a435a9a5a89a283a26289095a438389830349629a9090514f1f9f8f4f50509190005f508f5f5111100f8f4f8f91518f8f8f5f909f9f9f8f915e9482821f1e9454829482825f009e145f9e9f9f945e9e82549442545e5f42429e029f8223868686466346865050a3905086008c869090108c904c0c4c6363908c06904c868c46868b4b9c4856565c1c8b48488896168b0088888b885c5c8b4b0b4b88089696888b9c56889c998383991f834383998319435f5f84990083999f9f84834484598359435f5904034484448780518091478780801a915a51879a9a8000115a8740478091519a5a07809140478040004a8a2197578a619797524a9217978a8a8a1200575792618a4a0a8a8a5297619292a19252555b9797579595971b1a9a5a1797159a975a5700575b95559595955a9a555b959a9b959aa0a04d20578d5c1c9797a0a017978d5c978d5757005c0d4d8d9760604d978d8d8da0609c5e5b9b809e1e5c1c1b809b9b9b5e9b5c8040805b5c009c809b9e9e9c5e805b409c804000878c214f8f47614fa187a1874f874c8c8747618c0f87000c4c8c8f8f078c614c478c8f87554b4d8d848d8d8b8b95848b8d84154b44848b554d840d000b4b848b4d558404844484444a228a94948a945462944a628a544c148a8a4a8c8c944c0c000a8a548c8c8a4ca28c628c234b51999163918b8b91198b518b634b5951119191a38b4b0b00635991a3598b99998b9123588220826398a082588218a04263828298a39860a3a0829863006098a04242580260829994992094949454991a195a9a549a14595a995a6094a094545960009aa059999994609a5e834d8d831e43839e5283438d5e8d9e431252924d5e0d4d8d92839200838d83039e925255415d411f951d5d81959f815f5f159d5f819d5581819555819581819d009d815d9f0141825b21828282619b1b9919829b429b8259a1615ba15b618299594259a1a1004299029b8282808280538093808080538293424c821340808c8c404c0c4c8c4293808042005302400087585d9853471d5d9858531893879d9d134787988787478798935893075d93530093988749854549565685964589454996168456448485858984844484850985969605048400844486228620468046806280a062868646a0804080866040a08062a260608006a240868000008e419241814e814e4e5284819284818e4412528e810e8444819281815241840484440100) (by decide +kernel)

-- 37 vertices. Total for unordered pairs 1628.
set_option maxHeartbeats 8000000 in
theorem win37 : Below 37 (2 * cap 37) :=
  ofBound (code := 0x94942161919d1d61919151a154949414545d11919151a1515d9491549da194615d91949d97004f8f8f8f5a95959a1a5a951757155755558f8f0f4f55959a57958f955a9a4f979a958f884f0060201f88889f608fa060889f8f48888f8f8f0f4fa05f488f8808885f484f5f88a08f24846000209c9c641c609ca060849c9c64a4a4645c44845ca4a44484a0845c9c048484844461a2222100629ba1611b9b5b18985898a19b9b9b9862a258a2a29b98625ba1986198585b98838622866200864346a246868383438c8c4c834c83628c860c838c4c6286064683038383438b5a8b90819a004b50411a5a9090508181418b901090508b810b8b4b4b815a8b818181014124928364a4434b00a4928ba483834352649212648392528b830b8b4b4b52838b830383834361868621614650a100a146864d90504da18d8d901090500d868d8d4d8686064661868690a19999606020a04187a00059196087a0818141475981a087a0818147878707874781815901419923868699461e9e4659001999639e63a39ea3595e639986865ea39e86860646a386595e99515a9b915b915a919a1b1a00429a829a9191911191915182519a9b91825b5a428282025b42a08d6060209696964d6082420056164d968d8d8256a0960d8d8d8d4d8282824282560282425423948a96969694968a63a35600166314548a945663968a8a8a0a4a544aa38a4a5696948a835783905843504350989098181700975797839010905058838357979797839883035883439223a38d8d9393524d9263a34d638d00531312928d63520d538d8d4d93528d92a3928d53932457486488888864a49397a497175753001393649788a4935348578808888848979788539354558c94814c419495418181955494151400554c81958c550c818c4c54818c9481818101415d558e9d879d8e1d8e47958795878e159555004e4e4e0e558e5d478787078747875d87879d248e8c64994c8e648e59591999a48e8c644c4e004e4e0e8c0c8c8c4ca48e8c998e8c598c998e8e8e5c96961e8e1c9e5e8e5656168e969e4e4e004e0e5c8e5e969c9e8e5c9c8e56965e968423224462628e8e84a2638ea2638e63a2a34e4e4e000ea38ea244846284a2a20484848444514f4f8f8f8f505250918f51908f505291911211100f009051908f918f5290924f9091908f9c55985c588989891c98959818895815955555895c9595004949490989895c98899858959851935f919f1f89898991915189899f5353139111919151490049490989895f9f895f9153935d9e489d88881e1d899e5e9e89889d8948885d895e889d494900490908888848895d885e9d845784448489898784479787891757875789478997448449494900098707874704848484448b8a8b8a8d4c4b4b4d8a8b8c4d4a8a4d8a4c8a4c8b8a8c0d0c0b0a004b4a8c8a4a8b8d8b8a5494229462624b4b8585858585549494145485948b62a28b8b0b854b00454505a28b458b85928a858a5b859b52851b855b854a8a5285921292928a528a8a850a4a450045054a92455b859c5a5f5c9c1f5a9f1c851a5a859a9c9a859f859a5c9a9c5c5f85859c454500059c5f459a8588864886824686874647464242878287488847828688878286484787080706008282028242614f4f216180808061808f80804a808f8a808a8f8f0f4f8a8a8a0a4a8f4aa18000404040005d965f80961f801d96809f805656169d96805d9d568096965f5d809d9d9d5f8040004040009999858058808080855959191898589885808559988099589985809845454505404000400093939b805b801e809e1b5e5b80938053531393935e809e93535e8093935b9e80404040000083848344814341438441814242834381814183828144848281814484828182420403020100) (by decide +kernel)

-- 38 vertices. Total for unordered pairs 1729.
set_option maxHeartbeats 8000000 in
theorem win38 : Below 38 (2 * cap 38) :=
  ofBound (code := 0x61a149215f1f1e9e9ea19e5e9ea15f9e9f9f619e5e9f9f8989898909495f5ea19e49896189610023a3219ba1a1639b1b5b8545859b9ba18561a1a3635b9b5ba345a18585850545a1636185a424004264828f9d1d9d644282a48f5d8f9d9da48f5d0f8f4fa44f5d828f4f82648282028242498242008920605982a082421959998259996089a09982608989898909499982998249028242252464a500a56565a44164a4a5814192925281125281a4a4928181a465a5a5926481528101415f8ea2229f001f9f93534e8e624e8e5f9f9f1393538e8e0e4e8e935362935f938e9f8e6293a225a587606520006556a0965687a0961647566096a09647608787879665a507878747a596a58725a5905965996500505086461959998659998686461090905090869065a58606864690869086906323a3a38a565000509656908a961696564a968a106390508a8a0a8a4a96904a8a906390a3818190934153935050004c8c8c8141904c8113815310908c500c81538c4c8c90938181810141a424648e644e8e9a9a4c001a8c4e8e5a4c8c8ca49a8c8e0e4e0c8c8c8c4c8c5a649a8e5a8c9a865b42429b825646569b1b00829b9616965686864686825b9b5b8696829b86068646820282425e98a2229e62951e9e95959e001858951555a2959e5e9558985598986295555e5895a26298a299458559854e8e5985974e8e1900179759578597978e8e0e4e8e57459985858505458e99578581818b98419894989441989458180054541481544b814b588b810b8b8b4b8b8b5881818101415f9a5d9a945f1f9a1d9d5a1a9494540054149d54945d9d9a9d94945d9f9d5f5a9d9a945a949a878c875994874759944c4c8c1959545400148c54948c478c870c878c8c4c0787874794998c879292969552965695569595565557171615009212529695979255579692955592979552965792a08a8a60912060914a1c9c91a08a918a9c910051115c91609c5c510a8a4aa0514a8a91a05c9c6161a183219194919491a1919494545454145100118383834394519143839451a1830383614386928b935253934693538646868b4b869252131200864b938b8b0b538b4b8606864652868b865e9d5d9e9c8d9d1e1d1c8d9d5e8d9c5d9c9d5c8d9c004d4d0d5c8d5d8d9c8d5e9d9e4d9d5c8d876323a3a387478d638d8da3878b4b8747878b8b4b4d004d0d870b8b8b4b078787474d638b87a05b8d609b20608d8d8d1b5b5818589b9898608da04d4d000d5b8d988d9b8d9b58984d9b988d838e4f83834e8e5050504e8e8e4e8e908f838e4383100f0e008e4f9043834f908e8303838343885b9b889b9b9595881c1b5b5595889515555c95885c885b9b0048484808559b8895889b5c9c888f4f8891918f91888888919757179788575151118f0f8f4f48004848084f51888f888f579788455d888553939d1d53859d8545855d889d1393535d88859d484800480885850545889d938525a5a22265626565888888a262a288a58883884383838383434848480008a5a5888303628343498a8a49898989894a4c4c8c898a4b8a4c8b4a894b8a4b8c890c0b0a09008b8b4a8a49898b895f844f959f5f1f848f95958455848f5f15559f95848f0f8f4f554f849f8f00444404848484445e849a9a9191841e9a915a1a5e84915a84915151115e849a9e9a51849e9144004404845a8444a4246498648a84844a8a64845818588a84984aa4848a8458988a8a0a8a4a4444000484848444864580808087474685808546854580864787858046864785808786458085070605004040400049928049528989898d808d80898d809292529212524d4d4d0d89898909498080804000404000a263232280629a9a63805a1a62a2805aa29aa2809aa3639a809aa3a362a2805a80404000400061618080219ca19c9c1c9c809757179797575c61975c9797805c579c809780808040404000008181424241828484824182428281418284818143838182834381818443834444440403020100) (by decide +kernel)

-- 39 vertices. Total for unordered pairs 1833.
set_option maxHeartbeats 8000000 in
theorem win39 : Below 39 (2 * cap 39) :=
  ofBound (code := 0x5f91915890901f51989890905118989f58915f9111109090505f91505891989f5150909091905f004f569a568f1f968f5a961a8f9f96168f5a5f969f8f0f8f965f9a5a9f564f9f964f9f968f8f994f009da099208f991d995d8f1999608f5d609d59598f0f8f60995d9d59a04f99994f9d998f8f9e569b004e569e961e5b8e1b969e8e8e16965e5b8e5e8e8e0e965e9b5b9e569e4e964e9e968e8e589c974e009857978e981c8e5c9818178e5897575c988e8e0e97985c9c5857984e974e9c978e8e8d568d5692004d96965552959252558d16158d9212924d95920d8d8d8d92565552968d4d96928d8d942494574d009754649497546497178d8d14578d944d64970d8d8d8da4575497978d4d97948d2625a58c93a593004c93a553658c665365a68c1393666665938c0c8c934c93a553a6a54c8c938c518c9123a3a3544c00a3946354518c946394148c91119194638c0c8c944c9154a351a34c8c918c95a4245b8b55649b9b004b1b8b64559b9515955b8b8b9b649b8b8b0b5b958b559b4ba44b9b8b8ba25a8ba222529a9a9a4b008b1a526262928b5a92128b9a9a628b8b0b5a928b9a524ba24b9a8b8b8a8a5d23939d9353631d8a004a9d9d53635d8a1393a34a9d638a935d0a8a8a9d539d8a9d4a938a8a25948a5c9c5465548a1c4a009c9c946594148a5c944a659c8a945c0a8a8a549c9c8a9c4a948a51a4249189526489516452a4920049a4928991921211916492924991890989a45251a48949918926a689a22255a26689556295a2490062951595a2896666956295499589098955a2a6a2894995899388608822882053a0936253a0a0620048a260139388a0a062609388888808a05348a2a0488888a525a5238821886563a1a16365a1a1480061a3886188a1656361a388888808a1a148a3a148888858875d9d58218798871d985d879818986100479d619898479861985d9d58a1078787879d9847879e5a605e9a87209a1e875a9a1a9e87609a4700a09a5e9a479e605e9a5a9ea0078787879e9a47875f5f975b5786571f9b5b861b9b869717979b9700469f9b9f46975f9b5b9f57860686869f974686999c59865c21998699991c865c19998661619c460059a1994661995c9c59a1860686869c99468626a6595ea69999661e85859e9e19668585a65ea6590066999ea65e45a65945858505a68585458526848484844d4d66a68a8a4a4aa6668d8d8d8a8a8d660044440d8d8d0a8a8a8484a6044d4a844484252484848764658764a5a4656487a4654747a5a4a444004484a5a484a4a50784870484844744848484232286a28663a36263a286626263a2a34646a344440084a3a284a2a2840686048484464450a160a1a02120838383839090a09060616160a061901090900043435083a0a0a18350038383435f5f895e8983831f1e83839e9e49499f9e895e5f895e839f9e4300438909899e9f838303498343859c5d9d5c838383831d1c5d5c859c85855d9c9d5c45839d9c4343009c83458585058303834543505a9b5b9a9090909a5b5a1b1a828282829b5a5b9a9010909050829a0042429a9b825082028242588c598c5898994c4c9898828219188282588c8c59598299988c0c8c420042989982824c028242855697565756579685858582828282171696975796458296969682454242008585058282024542954f4f949555548f54559495548f55948f15148181818f0f819494819495810041414f818101419393924e4e5293538e93525392528e538e81811312818e810e9293819392814100414e8181014151888b8888888891514b4b8b8b5191484881818181119181818b8b0b888808414100814b480141504f4f4e4e908f8f8e8f8e8e8f8f8e8e8e8f8f8e8e90100f0e5080805080804f4e8000404040008c8c8b8c8b4d4d4c4c4b4b8b8b8c8c8d8d8b8c8c8b8b4d80800d0c0b804c8080804b40004040008988898888888889898a8a4a4a49494848898a8889884a80808049800a09088080484040004000858787868686878685858586878587858547474646458047468080458080450706054040400000848484848483838383838382828282828281818181814444444343434242424141410403020100) (by decide +kernel)

-- 40 vertices. Total for unordered pairs 1940.
set_option maxHeartbeats 8000000 in
theorem win40 : Below 40 (2 * cap 40) :=
  ofBound (code := 0x2654948c22a26266629466a6a294a6a294941494548c8c8c4c8c0c8c4c94624c668c8ca28c549427009f5f9c67869c1f9f461c5c5f9c5c869c86679ca79c5f869f46679c8686868606469f5c9f869c54940024a4946499648994995999198959949414945449a4998999944989098989894964895954949f5f250061a121611f9f619f845f65a1a19f9f654484a55fa19f848484446584a19fa504848484448798a16100a1216195956158985587189558159595559598a187554758878787078747a1984798872767a7a0a0006020881e9ea0885ea09e60889e674888a0485e88a0675e9e880888884888609ea7a0a09d642423600020649d1da09da3a063609d639da4a3a0a45d9d9da3a3a4a4a0635d9d6460a35d9d6283976161222100a162614383a25783175797a2a2834397a18357a2a2978362a197a28303838343662664249a9064a4005aa466a61a9a9090505aa4909a901090509a909aa4a4509a669064a65a909a629a8b9a8b228f625a004f8b4f1a8f4ba28b5aa28f9a8b8f0f4f8b8b0b4b4b629a8f8b8ba25a8f9a81468161618f2161864f00864f8f8f81814186418f818f810f4f468f8f868686860646818181014166269ba65883834366989b001ba65b18835898a65b8343985b83a6a65898839b9866a683038383439c5c59939c8f8f999c4f4f1c008f195c5999939313538f8f0f4f998f8f939953998f93535c598f939e5f825f555e959e1f1e9e9f82004295829f15959555955f5e9e55825e959e9e4295828282028242a59b25658297975782829b5b1b420097175782655b9ba5975b9b5782a597659b42978282820282429c5c8ba3238b6396964b961c5c8b9600561663969ca38b568b968b8b0b4b4b96639c8b8b5ca35696a08d59998d60602096a08d96598d195600164d96998da05699960d8d8d4d9996994d8d8d6059569681908190589081575098415897905718170097419081901081505790589798509881908181810141928d929a239a638d5a5a8da3921a8d634d8d00525212529a9a920d8d8d4d9292634d8d8d925a929a27672565926781a7a5a741a792926581814152005212528181929267a5a76592a781a58181810141889b84449248848884889b5b1b925b9b9b885252001252485b888484844488088888480484848444549454935593959195959491535593959594151413001191915155919193515395959153519554918e834989928383438e898e4383928983838e52525212004e4e0e924e498909898989498303838343885f9f5f96489f881f888e96885f965656169f9648884e004e0e964e968e8808888848888e9f56968e9b9b9d9d5e5d9d8e1e1d5b1b5e5b9b9b8e9e9d5b8e4e4e000e9d4e5e8e8e8e8e5d9d9b8e9b5d9d4c8c91908c8c8f91504f4f8f4f8f8f909050918c8f5111100f008c0c8c4c51504c8f8c8c518c8f918646978a55978657868a46869755578a175715958a559597868a004a4a0a86868606464a9795868a2767a78a476787a78e8a8ea78e8787878a8e87678a8e4e4e4e0e4a004a0a87870787474a8e47a7878a984989585e989e9e1e9e58985e89188a588a898a8949985e894a4a000a09898989494a899e988a4c8c84448b8b848d844b8d8b848b8d4b4d8b4d8c44848b8c8b4c0d0c0b004b844c4d8b0484848444a58525658585a591a54b858ba58b654ba58b9165855111858b5185850b4b00454545058b5185a591628585908522a26250628593539093909050939313538510905085858593450045450553a28590934c8582a3238563a3828285a38242426382a3638c85a385858c4c850c854c454500450582820282426626859d85855d8d669d1d669d8d8da64d8d4d9d858d85855d9d0d85854d45454500058da6855d9d864649894748868886884686888787878688868948884948868746474986090807060088894786878aa46424a4936480648a80805380808a8a808a8013538093938a4a4a4a0a8a53808a9300404040009c5c91809c6060209ca0801c5c80805c60809180805111919151a091918051a0809c914000404000879a5980479a87805a5a8080591a198759805a80809a809a998799479a80878707874740400040005494548096945d80969d1d809d80805656169414805480565d96969496809496805d9d404040000081838144828381438282414382424281814182414481438181838482844483844281820403020100) (by decide +kernel)

-- 41 vertices. Total for unordered pairs 2050.
set_option maxHeartbeats 8000000 in
theorem win41 : Below 41 (2 * cap 41) :=
  ofBound (code := 0x89549749899421619489575494578997176194149457548949948997a189098997944994976189a1a40055a42464a4935393959387475587958787159313475364a487a45355a464930787879587a447875455009e955e44949e941e845494559e9594951514949e54845e949e84559e9444959484045e84844496a3a30063235d5696a3631d96568686465d169686869d469da386a35d5663a3968606869da38646864927a36300235089a7a3639090a7a7899089a3678967a7a710499050a7a763098967a34990a3508990a4645e252400a4a58a4a1e658aa58a9ea5a5659e9ea49ea5645e8a4aa5a50a648aa4654a9e5ea48a9e9c90445d509000909c5c841d1c5c9c9c905d9c845c9d9d9c109090505d849090449c9d84048450844428a0a856829682002060a09696568282426816966860a0a042a89682a056a068969682a88260028242615383a193839f21001f43935f9f5f939f83619393134353a183839f53a15fa19383939f83036183439a9a9a8a8a4a5c6020008a9a1c5c1a9a5a5a9c5a5c609a9c8a8a8a4aa09a0a8a8a9c9a4a9c609a8aa08fa326636323a683438300a3a68fa64f8f83a366668343a68f0f834f8fa6634fa683a38f6603838343578ca225a26522978c97a500628c574c8c176597974c578c628c97a20c8ca5974c97658c6297a2a5a2549b549ba29f22945f1f9462001b5f5b9b945b9414949b54629b949f9b9b5f94a25b949f629fa29ba296479c5687965c56965c99961c009919598716875c87479c9c59879959569c99960787879c8796478757555597959f97975f1f95575f98005818179515959557989898959f97555f979595589f95975898988f8c8f8c8f8f8c988c984f4c5b1b5800188c5b989b4c9b8c8f0f8f4f0c8c8f4f4c5b588c8c8f589898829a9a4682868242825a998699591a19005a825a86869a4642598682599a9a9999860686828202464228929a5da89d5d68925a921d9a921a9a5a009d5a689d12929da852925d929a689d529aa89d529a9292618b8b25a5659b21619ba5655b1b8b5b9ba1004b9ba18b8ba19b4b8b8b0ba5a14b5b658b8ba1619ba19a27268b67a6a68b9a5a669a9a8b1a9a5a5a4b0066678b8ba7a64b8b8b0b9aa74b679a8b66a69aa7a628912691a8a65c68915c669c1c5c9c9c91689c66005191119ca6519191919c68a69c51a866a6a891a69127918c67a78c602060a04c918ca04c8c8ca06751009111a78c51910c8ca0a74c67518c8c60a091a057478397878397834383435787475787971787878e83004e8e830e4e974e8e978e078787830383474354535446938694935393948654948686468e868e14134e008e8e0e4e534e8e948e860686948e8646868264a2a224642242828d8d6262a2828242a282a4a2a48d8d004d4d0da28d4d64a2a4828d628202824249895e9e495e8d899e8d1e99995999195989999e89998d8d4d004d0d598d4d09899999499e5e8d899e918b8b8b8d8d8d8b918d8d92918b8b8d91524b4b515112114d4d000d8b0b4d8d4b52518b8b528d91928f908f8a504a50908a4a4f908a8f8a4f8f8e8e8e8e8e4e4e100f0e008f4e0a4f8a8e8e4a908e508a909d53885d939d5d935393991d99599919595d888893139d539d5988990048888808939348489399888896555556959688569695958896565588958e16158e884e4e8e8e0e4e48008888088e8e48488e96888885a3a36363238d9f5f1f63a35f9f5f8d9f9fa39f9f9f8d8d4d4d4d0d8585004545858505859f8d458528648fa42464a468a8854fa8a88fa84f8f68a8a468a4a8a8640f8f4f8585450045858505858fa44585858b448b8585448b8c85844c848b8b4c8c8c4b4b844c8b8b84854b850c0b45450085850504848445449227a78167a79b9b929b92925b1b925b81525b679b671281a79b52929b92818181004141815281014191819125a565a5989198a565918158581898659851518111989851919191818181410041818158014149818881494a88898a4a89888a818a8881898888898881818949884a48480a09084141004881810141a6a626a2a2a6228080a2666262a2a68880a28866668880a662a688a24848888808808048004040400092925e9e9e5e806020601e92a092929e8052a09e9e601292805e5292a0929e9e8052808040004040006190809850905021619880909098585818986198a1a180981090905098a1909080805880404000400085478046858580808085808687478686468786878686474680858685858545454507060540404000008281448182834442438343848481828242838284848343814283838284848181444141410403020100) (by decide +kernel)

-- 42 vertices. Total for unordered pairs 2167.
set_option maxHeartbeats 8000000 in
theorem win42 : Below 42 (2 * cap 42) :=
  ofBound (code := 0x84858487868685848784878685868584874746454485848786868584874544474607060504454447468000828180834043424183828180818083828180838282818083404342418382818041404342030201008ba1008ba1a1619b215b9b8b1d4b1ba19d61a15b8b9b5b9d5da18b9da15d0b9d4b5d8b9d4ba18b619da18aa0a0008aa05a609a204a9a8a1c601aa09c9aa05a8aa05a9c5c5c8a9ca05c0a9c4aa08a9c4aa08a609c89a3a3a30089235963991f4999899f6319a38999a3595fa3599fa35f899f495f099f49a3899f9fa3896388a288a2a20098225862881e4898a29e6218588898a29e5ea2589ea25e889e485e089e48a288629ea2888040615a25a100a5219a65a5a180a11a6561a1805aa5a55aa5a140a5a19aa1a56580a5409aa1806180008343a06059249900a4208364a4a060a01964a4a08359a0a459a49943a4a083a0a464a0a4439903836083824227a36358239800a7a38267a76763a31858a7a382a7a3a758a39842a76782a3a798a3a7428202826381415b26a262a6229b00a6a281661b6662a2815ba6a25ba6a2a6a6a29b41a66681a2419ba2a6628101818a8e934a258a65a5a59300938e8e5393658e939353a5138ea54e930e534ea50a654aa58a934a4e938ea5898d899249249264a4a48d00928d8d529264a49292524d128da44d920d5249a4096449a48992a44d928d888c27889148a79167a78c8c0091678c519151a79191a74c118c514c910c6748a7089148a7888ca74c918b8f4b268b90a6a69066908f8f0090668f509050a6908fa64f100f504f900b664ba68b904ba6908fa64f96a0276093a0a7606720539367a000a0a096931653561396a756939653a067a0a796a056a796a0a7609695a3a326639223a66366a35292669500a3a355921552551295a6a39295529566a3a695a355a695a3a66394a291a225626522a56265a25191a29400a251549114a554119451a29194a59465a2a594a2546294a2a597a16190a124616421a49064a150a1a197001750579097a457109750a190a1a4976457a497a1a46197a147879895875898985887958751989555511800981591559511585198958787c74798078755879598479146865b9b9486869b9b5b9b9486501b94545090009b145b54941086509b949b86c6468606865490949b464585855a9a975a859a9a539a9785531a97571793009a135a57979785539a459a85c5578505854593979a448496845999995984998452999656521996991692009612595699968452c44499848456840499449296958d5b9f5f8d9f9b8d5b1f4d9b8d1b559f95555b159b0095959f4d5f0d9f955f9f9f959b559f9f4d9b8d948c8c5a9e5e5a9e9a8c8c1e4c9a941a549e9a545a149e0094949e4c5e0c9e945e9e9e949a548c9e4c9a978f5d8f599d8f599d99998f1d4f9d97195717995759979d00970f9d4f5d9d9d975d579d9799998f9d4f968e9c5c8e58988e589c4e988e1c569c96185816985696969c005c0e9c4e5c9c9c9698569c964e988e9c8040915c918d40918d9c8d4d511c8d80519151808d914d8d115c009c0d915c9c8d9191409c8d804d800083438c905f909f43908c1f8c4c50908c83509050838c5f4c8c1090009f0c905f9f8c8c90439f03834c838242938f935e8f9e4293531e8f4f53938f828f935382135e4f8f0f93009e8f935e9e9e8f93428202824f81415d928e92928e9d414e521d8e8152928e818e92528e125d4e9d0e92009d8e925d419d8e924e8101814585275c4989a78567a78949671c679c89a789a745e7a789a75c5c9c89a7009c09a74985058545a7899c448488265f48a6a684661f884866a6669f88e688a6445fa688a6a65f9f88a6009f08844884049f44a68847874b8b255e65a5a587651e8b4b8ba5659e47e58ba5a55ea58b8ba55e9e0ba5009e07874b878b9e47a546865d4a8a248664a4a44a641d8a9d8aa464a446e48a8aa45da49d8aa45d9d0aa4008606864aa48a9d4629418981499789819741894997898197975717a957a9978957979781894149a909a900696969a9a901a9294096888048408880968888489656809696a916a9569696885640968088a948a90869006969a9a9a90029434b958b8395438b83958b8b4b9555839555a915a95595958b8b4395830ba94ba96969006903a9a9a92942824a948a8294428a4a948a8a94945482a954a9148a549494828a4294a90aa94a69696900a902a9a9452885a28e62a822a8624ea28e8ea285628e858e45a28e8ea24ea80ea84e458e85a2a8a805a80068686844286184a18d61a821a88d4da18d8da18461a1848d444d8d8da14da80da8a1448d84a8a8a8046800686847288c6087a0a860a8208c8c4ca0608ca08747a0878ca04c8c8ca84ca80c87a0478c07a8a8a8686800684628a38f638623a863a8a38f8f4f86638fa38f46a3868fa34f8f0fa84fa88f86a346a806a8a868686800) (by decide +kernel)

-- 43 vertices. Total for unordered pairs 2297.
set_option maxHeartbeats 8000000 in
theorem win43 : Below 43 (2 * cap 43) :=
  ofBound (code := 0x88c889888b8a8b8a89884b4a49484a49484b8b8a8988888988898a89888b0b0a090849484b4a8a89888b8400c447464544848786858584858484878685868584874645444785848786454447460706050487868584c0c0004342414041404342818083824342414082818083838281808382818080838281838281800302010087474300c325c38387439487a5835443878394946594148394944754a5a554a58347940787658703836583864642c200c224978286425786a4829742868217976497468297975757a4a497a48246860686648202826485454127c100c141968185815685a7819641859616966796458196a75656a74596a7816785058567810181844440c026c00084409580a6805584848095406695159595954480a6a65555804495a684668404806680009f9141a19f4191009f21911fa16151a191419f5f91a19161a1115f9f519fa15f91a1919fa19f51618101819e904090a09e4090009e20501ea0609ea09040905e90a05e60a010a09e509e905e90a0509ea09e806080009d93434393a39d2393009d63531da3439da393a3935d93135d63a39da39d53a3935d939d539da3038363839c92429c4292a29c229200a262521c92429ca292a2925ca2125c62529ca29c92a2925ca29c529c820282624b90a39057a397235063900090a3a39797904b17979097a39763105757508b0b8b908b50974ba3a39763904a93a2969356a293225362a20093a24a9696939616969313a296628a5656538a0a8a93a253964a93a296624992a1a195925561922152a1a1009292499595929515956112a195528955559289098949a152956192a1954891a054a094915160912091a0a0009491489494919414946011a054518854889188089448a051946091a04a8a43438f838a838a438f8f4a838f00ca19ca4f8a994f8a4f8a990f8f598f8a0a8a5983998f4a0383598349894289428e828e8289428e8e4982c900c9184e4e899898894e898e0e8e58588909894982988e820282584888418188418d418d8188818d8d481bc800c89b4d4d88889b884d5b8d0d8d885b88088d48819b5b8101814b8b408c808b408b408c804b808c8ccb1acb008b9a4c4c4c8b9a8b8c5a8c0c0b8b5a8b9a8c4b80805a80009fa6a68f268e665f9f9fa61f8e8f8e4f4e8f9f004ea64fa64f4e5f0f0e9f8f5f8f8ea69f669fa68f669fa69ea5a5658e258da55e9e9e8d1e8d8e9e4e4d8e4e004da55ea54e4d8e0e0d9ea55e8e8da59e659ea58e659e9da4a48c648d249da45d9d8d8c1d8c8d9d4d4ca44d004c4c5da44d9d8d0d0c8ca45d8d9da49d649da48d649ca7a7278f678c9c9ca75c8f8c8f1c4f8c9c4c4fa74c004c4f5ca70f9c8c0c8c8fa75c679ca79c679ca78c8646a1a1469e86615e219ea11e6186a18c864c865e4c4c00a1a19e8c9e8c0c8c5ea146860686866186a18c8545a085a0459d9d605d2085a01d604fa08f854f855d4f9d00a0a00f8f9d8f458f5da0858505858f6085a08444a39c84a344239c635c6384a31c844ea38e4e4e845ca39c00a38e0e8e9ca3448e5c84848404a38e63848747a2479f87a25f229f621f6287a28d874da25f4d4d87a2a29f009f8d0d8d5fa2478d0787878787a28d629b929b5457949797929b52579b52541b975b94179794149412979700579b54975b92949497529b5b979bd79a919a965756975196919a57569a51971a965a17169697969711965700569a97965a919a979651d65a969a99909996955655995095905056559959961995961615959595961099560055909695595099969599d559959893985495945593985394985355549458951894951514139494955498550058939594945398959498d4582a4598859f45985f989f851faaaaaaaa58aa185f85989898459f5f85989f58006a6a6aaaaa05aaea9885582a449b9b849e44845e9b9eaa1eaaaa1baa5baa9b5e849b5e9b449e5b849b9e6a006a6aaaaaaa045bea9b842a479a479a879d9d875d9aaaaa1daaaa1aaa5a9a9a5d879d5d9a479d5a879a6a6a006a07aaaaaa875aea9a2a46999c469986999c865caaaaaa1c59aa19aa8699995c469c5c99999c59866a6a6a00aa06aaaa998659ea4929a727a967a990508990509049a7a749908990908967a9a9a910a78950a7a9a909a9006969696789a7904829a6a926a96693935388a653934888a648936693938813a9a9a9a6a68853a9a9a90869006969936688a64b29a565a925a98b9292524ba55292928ba54b8b659292a912a9a952a5a58b0ba9a9a969690069a592658b4a29a4a964a924518a9191914aa4514a918aa4918a6491a9a911a98a51a4a4a90aa9a9696969008aa491649ba72827a867a861a821a8a19b61a71ba85ba89ba7a167619ba1a75be89ba7e85ba79b67a1a79b006868689aa628a826a866a860a820a6a09a60a81aa85a669aa6a0a6609aa0a65ae89a9ae85aa69a66a0a66800686899a52865a825a823a863a863a5a39959a819a8a36599a5a3a5639999a559e8a599e859a59965a36868006898a428a864a824a822a8629862a4a2a858a818a4a2649898a2a462e898a45858a498e8a2a4986468686800) (by decide +kernel)

-- 44 vertices. Total for unordered pairs 2410.
set_option maxHeartbeats 8000000 in
theorem win44 : Below 44 (2 * cap 44) :=
  ofBound (code := 0x59845a92929a99999a999a92929a999a1a1999845a59849a129944845252849a994444845284045984845a59005887989191999998999898919199989919188787595847991198878751514799984707875187595887878658005b989b90909b989b98989b90901b9b98185b8686589b469810508686504646989b8606865086585b865a855b00939b9a939b9a9b9a939b9a931b1a9a9b5b5a8585139a459b535385859a45459b5385058585855b5a8e82828e00a12582654221a54e8261a1a1a5a142a582618e4e4ea5a58e0e8e65a5a142a18e8e8282a50261658d8d81818100a024a4644120a04d816041a0a4a08da48160a44d4da4648d0d8da0a4a041818d8d8164a40160808c8c80278000a323a7674063a34c80a340a3a7638ca780a7a74c4c8c678c0c40a3a7a380808c8c6367a70083838f8fa22683004322a6668362a24fa6a243a283628fa64fa6a64f0f8f668fa243a2a68f83838f036266a683839797658325430083a5a51f575f9757a5439f179f835f9f9fa5a5835f9765a5439f579783839703a597659682829642648224a40082a4961e565e9e56a4425e169e82a49e9ea464825e9656a4429e969682826402a4969595818127416781a7a700815d951d55419d55a7815d159da7a79d9d9567815d9d55a74181959581956701a7809494808026406680a6a600545c941ca6409c549c805c149ca6a69c5c946680409c54a680809494a69466008e94948e4e9463a3239d5d5400a31d94a39da354635d9d144e4e9d9d8e0e8e5d9da354a38e8e949463949d948d8d9797a24d976257229c5c9700a21c57a29ca217625c9c9c4d4d9c5c8d0d8da29ca257978d8d979762979c968c8c9661a14c965f56219f1f9600a1a156a19f9f16615f9f9f4c4c8c5f8c0c56a19fa196968c8c9f96619695958f8f9560a04f9e5e5520a01e95009ea055a05e9e15604f9e9e4f0f8f5e8fa055a09e8f95958f959e9560a8a929288141978157974181975781970068c16917a881a968a9a869a8a881a9a9a8a8418169688197a901a82baba82880804096805696409696568068006bc0a816ab80686ba8aba8abab8040a8abab8080686bab96a8002b2aaaab958383434383559583959555c36b006a83ab15aaaa6b6aab83abaaaaaa43abaa6a83836b03aa95abaa2a29a942948282944282545482949469c26a00a982aa14aaa96a69a982aaa9a9a942aa6a698282aa02a99488885b5ba38863a3235e889e631ea35e1b9ba39b009e9ea3889e9e889ea35ea388a38808489b9b48639e48a35a8b8b5aa2a28b629d225d8b5d621da29a1a9aa2a2009d9d8b8b9d9da29da25d0b8ba28b4b4b9a9aa2629d4b59598a8a61a1a18a8a9c215ca15c611ca19919999ca1009c9c8a8a9c5ca19ca18a0a8aa1994a4a994aa1619c895858898960a0a05f899f201fa05f6098a098189f9fa0009f9f8989a05fa09fa0890989989849499f49a0608e478f284e8f8e4f8e8f8e8f4e8f8e4f68688787a8a88f8e004ea84f0f0e8e8f47a8a847078e688f8f8ea8a82b8d468e4e4d8e8d8e8d8e8d4e4d8e8d866b6b868dabab8e4e004dab8e0e0d8d4646abab8e068d6bab8e8dab8d2a8c458c4d4c8d8c8d8c8d8c4d4c8d85856a6a8d8caaaaaa4d004c8c8d0d0caa4545aa6a8d058caaaa8d8c448c298f8c8f4c4f8c8f8c8f8c8f4c4f69848469a98c8fa94fa94c000f8f8c0ca9a944448f698c048fa9a98c9093505393649024a4649c5c935c901c90939c909ca45c9c1393901000539c50939c90905390935064a4a49c52939253279267935fa7679f1f925f939393929f9f9fa75f131292935300529f93929f93535293929f67a7a752519291922691669e5ea666921e915e9e9292915e9e9ea6921211919e5200519292919e91525192a69e66a69051509165912590659d5da55d911d90909d9191a55d9d9d90911110509d51009d91919091905150a5a59d6596474696808040968056964096965680865687868716868047468786878686960046d64707068687869687009595464595838343438355958395955585855586838615858546458695868585460045d586060585038595864494944542948282944282545482949485848454848285148584454484948584d44500448485050485028494444797978141978157974181975781975784878717878184478487448787978447d744000787840497840187aa2aaa5393888b93888b888b93888b9393936a6a484baaaa13936a935353aaaa0b8b8808004b9348aaaa484b52a929a992928b8a8a8b8a8b92928b8a69929269a94b4aa992129269a95252a90b0a8a8b4b004a924aa9a94ba851a8288991918a8a898a898991918a68689191a8a84a4968911191a8a851518a0a0989914a00494a49a8a82bab50ab898890908889888989889090906b6b9048abab49906b901050abab508889090848904900ab4948ab59598a8aa364632423648aa463a4a38aa399199963a44aa3a48a8aa464a3a4a38a0a8aa3994a4a9900a4a4a38958588927a26762a72267898962a7a298a29818a262a749a7a78989a267a2a7a289098998984949a200a7a788885b5b6126a16688a62166a18861a61b9ba19b48a161a688a6a688a6a166a188a18808489b9b48a6a100a65a8b8b5a656025a0658ba520a5a08b609a1a9aa0a54ba0608b8ba5a5a0a5a0650b8ba08b4b4b9a9aa5a5a000) (by decide +kernel)

-- 45 vertices. Total for unordered pairs 2544.
set_option maxHeartbeats 8000000 in
theorem win45 : Below 45 (2 * cap 45) :=
  ofBound (code := 0x8ba4a487814b81248b874741814781418781a481874b47878187648b41878b640b87648b07814ba4818701a4a6008a80a686264a80468a864640808680408080a646864a86868040668a66868a660a86808a06804aa6a6860089a5008882a5822549884889824842428882a58282494888828888894265896588886509088289a5824902a58891918d009891984d5198228da2919891588da251184da26258628d11588da20d918d8d8d62a28d4d98989898518c909090009a509a4c8c9a219aa1908c905a1aa150614ca18c5a618c105a90a10c8c8c8c8c61a19a4c9a509a9a8f8e8f998f004e4f99238e998f99a3598e8f4f19a3a3634e638e59598e0f0e8fa38e8e8ea38e6399994e994f994b2b9090504e00ab8b8b8e90abab90908e8b908e50ab4b4e908e8bab108e0e8b8b0b6b8e8b8b6b4bab4e508b6b8f4a2a4d8f4f8a00aa8f8a8d8faaaa8a8f8d4f8f8d4daa4a8a8f8d8daa0f8a0d8a8d0a6a6a8a8a4d4aaa6a4f8a2c9149514c91ac89008c9189ac91ac8c89918c5191494cac8c8991118cac89890c6c8c09896c89ac4c49896c5196469694962786a796009686469654869494a767544616a71486a7a794676786565686865694069654a79486869595482993959588a988009553489593889353a969a94815a9138869a993556988885588085593a99553889388479797972892a897879787009752479292876852a817a84787a8129268a887576887875792075752a89787879241469d93938186818146538600819d1d4193535d8146869386139d9d9d4193869d818686938106c15d535d01869c40488092928088808848529c0080921c4080525c9248889c8812409c9c9c928888808808928052c05c885c00479b42948294828287548747829b0042941b5b8254879447149b879b429b879b948787828207945b54c202875ba0844299825982828484a09920994200a082a01982a0848444605959429999c244c244828282609904a0026099419f8358988183818198839f411f9881009f819f18839f8358435f9858414398c181c1435f81819f980398015f85409e805a9a8085809e9a859a401e9e80001a809e85859e5e5a45409a5ac0459a4580c0805e80059e9a5e9a008f9b8f93284fa84fa88f5368539b5b938f1b008fa8a8a8939b139b9b680f8f8f689b8f93939b935ba8539b4f5b91919d519227a7a7516791525d529d1d9291a7009192a7a79d9d12119d67679191929d9192929d525da75d9d519c909029509450a9a95469909c5c54901c9490a900a994a9149c9c69109c90699090949c9c9494a9545c505c9c8946494d6186864d49468d2146a1a186898da1a18d0086a186866189a18d890d898d86098961064dc6498986864b8b48884c634b884c23488ca348a38c888b8ca3a3a300886388888c8ba38b8b0c0b8c88088b634b4cc8888b88474a8a62874e4e4a878e2247a2a2478a8e87a28ea287a200876287a28e8a0e8a8a870a8e62078ac74a4e87878a9e849e58846398848423989e84981e44585e9e8418a3638400c4c49858a3a39844a344c4a35e639e04985e989ea0a083625a83839a83a0229a20839a60435a1aa08383a262c300c3a29a5a43a29ac3a24362a2609aa003a0609a859f9f856159858599999f21991f85595f4585199f6185a1c5c50059a1999945a145c5a15f61a105999f999f5f6440a429a45980a924996999994080598040801969a4a4a9a9a95900a999996964a4806480a4808099a499a400a666425828a62682a8989868829842425882688218a8a6a658a8a89800a866986866a6828282a6a682980298a641a565a55a27a72581679a9a41819a81415a1a6781a5a7a5a75aa7a79a0067659a8165a5a581819aa581a5019a95668395a627269583675595838395a743c383678383a615a743a7a7666700c3c36655439555a6a69503a683a68597652997a5852597976957978585c5a9458585691785a5a9a94569a965c500c5456557a5975705a597a5a585648496a4289696842456966884968444c4a8688484a4168444a8a86468a8c4c40056446456a4969604a484a4a42c669685969626856c569685ac8585c5ac458585a68516a696c545ac66ac66455600a6ac566c960596a6a66c85952b659584956b258484559584ab8444c4aba58484a584154495c4abab65556544ab00a595556ba5049584a56b64972a979783836a249783578383aaaa43c383a48317a483c3439764aaaa435764a4aa006a975797a4036a83a4969f2a629696966a9656229fa21faaaa5f9fa29f9faa166296625f9faaaaa2a25656a26a00a29696969f6a9f5f2c959e95619595956c9e5521aca11e9eac5e9ea19e61ac155e9561ac9eac55a1a16c55a19500a19e95955e6c9ea02b979797636b979723a05720aba360a0aba0a0a31763ab636097ababa0a357a3a36b57a3970097a097a0606b4b8b8d4d92924b4d8b8b8d52cb525b92921b5b528d4d4bcb9b9b128d8b8d8b0d8b0b8d8d8b8b8d00cbcb9b8b5b8c4a8a944c948a4a4c548a8c5dca541d94948c5d54ca4c4a149d9d8c8c8a8a8a0c8c0a8c8c8a8aca00ca5d9d8a898e4993934e4e89498e5389535cc9931c93538e5c49c94e9c139c898e8e0e89898e8e09898e89c9c900895c9c9e902a90509d506aaa9eaa905daa1e1d905e905d50aaaa9e5e9d9d9d10aa90aa90909d6a6a5e9d9e5daa009d9e2ca08f9c8f4fac4f6c8fa0ac205cac601c8f4f8f5ca0acac9c609cac9c0f8f8fac6c8f9c9c6c60aca05ca0009c912b9f519b916bab51ab919fab1f5b915f1b5b5191ab9fab9b9b5f11ab9bab91919b6b915f9b6b5bab9f9b9f00) (by decide +kernel)

-- 46 vertices. Total for unordered pairs 2672.
set_option maxHeartbeats 8000000 in
theorem win46 : Below 46 (2 * cap 46) :=
  ofBound (code := 0xa29860a04e8ea2985860228e206258a06298a0981862cea0a04e98ce4ea20e8e8e8e8e98a2608e8e8e5898a2989c002b8a9c4a9d9d9c8a5d5c5c9d9c6b1d1c9c4a5dab9c8a9c9d9c8a9d9d5c8a8aca8a0a4aab8a6b9c5d9dab6b9d9e2c008186465e9e819e9e81acc1861e6c6c8181865e414186869ec14681ac86819e866cac469e069e419e5e0181608997002989a08957496057972097c9a0978989a9891789a0a089a969a969a04969974909c960a9a99797a05789aa8f912a00914c91aa8f8c8f8f6a8c8c914f4f8c51cc6a8f518f8c4c114c0f8caa0c8faa6a9191514f8c8c8faa914e4a468a86008ec64b8a8b8e8b8e86868a8a8b4a868e8b8a864b4e8a464e8b0e8a8e0b0a4a468a064b8e8b8b8686939e5e8c4c930093939e23cc53638c1e6393a38ca35ecc939363134c8c4c8c53530ca3cc93a39e9e8c8c8c5e9ecc9f99828d99c28200998d995f8d821f42599f8d8219829f4d829f4d5f5982828d0d9f828d4d5f4299429959028d9f83a19757974ba18300838b572197838383618b8343431797614b6143838b8b8ba1830b8b978ba18b4b97038b57a1588998498989988998009b9880898058809b1b899818895b405b899880805b9849c09b49094080809b4058988000605d9d60a094279d949400a0a72094671d9d54a05da0a094a01467a79d9d94a0a767549da0546094945d9da09d942d5c975797addc5f57adad005c6d1fad9c1c9c9f9f6d17979c9f9c5fd7ad5c6d9f9f979c975fad9f9c97979f579f935c9ca5959353932595935c00959c939c1c9c9595a5659315a513a555935c535393659c939555959c956595a5552da3c72a6aad6387aaaa236d8700ad8763ada347a36d6a874763a38787adaa6daaa3a3876aa307c787a3ad47aa8762a288a29288922692888822a2a200a6a6628852669262928848a6128892a2a266528892a6089248a6885266a248586b2bc2a7ab274298586798a7828200a7ab98828218abab82a76798ab828298826782ab98ab426b42ab58026b98a32c6ca399ac6359998423acac6399a3006ca3ac199984848463a3995944ac849984a36cac84a399840459994444622c6c8f4faca1a2618fac2221a262ac6c004facaca2628f618f61a28f8f0fa1a18f8f6caca2a1ac4faca18fa2a1a48f968f4f9494969424548f8f9494a4944f0056cf649616a41496968f8f0fcf568f5496645496944f96a48f5664874a8a87924a9287928a8792874752878a8a560092929616479696128792968a56528a0a4a92078a879652475687835d919151919d2643835da6839d66831d9dc383004383a6519da643119d91c36683839da6919151a65d03669d912d9e5ea4c3ad5e8343249e6d836d831e83ad6483430083a4a4a49e4383ada46da48383a464a49e9e9ea4035e9e646281412a6aa5c1a225aaaa22656a628181628181a5a20041a5a5a5a2aa81a2a281aa65aa6aa2aa81a54165c10181c18141819b9a8d4d815b9b818d9a8d81819b1b1a8d9b41009a5b4d5ac1815b8d0d9a9b5a4d9b5a819b419a8d018187a191875191a187614087a121478087806180475180a18700806187118091a1a191a18780400751874091478000a3a388a39b4b63884b5b23888b6348a3639b1b9ba39b8b5b8800a388888b5b8b9ba30b8b9b08a3484b888b8b9b484ea1a78da74e274d618d678e218e8d67a7618d8d8d8ea14d61a700a7a14ea10e0d678e8d4dcda18e8e8ea18d8da1839ac38c4c9a4c5f43838c5f839a1f83839f9a1a4343835a9a9f8c00834c8c8c9a0c835a9a5f5a9f8c8c039a9a9fc68646692946a959959599c6559586865995a9951999a9c61586959900a9698699698686a9465506a995599586554e84848c4c4e4c858584848e8e8e8c854485858c848e848484854e4c8c00450e8e0c458ec484858e05048c4544449c5c9c692985a985855b9b5c5ca99c859c1c1b9ba99b9c5b9c5b9ca9694500859b69459c9b9b85a90585c5459b9b2da8a8ad9028539393ad936d536dad939093d0a8d06dad9393a81390a81090005350686893a8ad685050ad9090909389964989895326934993a653896693a69356566689891693961396a69396530093c94909a696c9a696a666568990d0a7692990279292d06792a7a7526790a9a9529292a992a9a7671269106950a7009092a99292a9505052909090a8a8a8a585289485259454a565949485948554a8a5a56594a514a5a5a8454568c5850068a854856805856545a594a82c6c498928c989a849acacac899aac6c6c891aac89895a9aa8895aa8a8ac68499a680009a85a68a8ac9a9a9a89a44a8a2a6a4a8d4daa24aaaa8d6a8da48a8a644a8d646a4da4a44d8aaacaa48a0daa8a0a00a48a8acaa4a48d8d649f8646c08646945f9440545f80941f86809f549f86809f944014c05f468094869f9f54868000800694409f9f8000609a8260959a8242959560a055208242a0959a1a8282a05a15a0955a558282a0829a825a9a95009542959a029a55a86b2b915128ab88a888888891c8486b91ab88a851ababab5148a88811a89168c8916868a8089100a88891ab6b48908f828f4f4b82424b8f8b8f8b828242904f4f8282828b8f824b90908f100f5082500b8bc28b428b00508b029090905d41819090909d81405d81809d80811d9d80815d80414140809090801090508150909d8040808050009d900100589998a592a59259255899926598525859a598521918659299a5a5125992d2989952659298929299a5990098a598879e5e8785855e26859e87a68747661ea6858547665ec58747859e878745458566854587a6a6079e05859e009e87976b2b5797abab96578484579797976b4497565684ab171684969696ab449684568497969684966b840497ab0044a48484a49588c48895248488559548a44495649584648484154895885544a484a48488a4640855488404a4954400) (by decide +kernel)

-- 47 vertices. Total for unordered pairs 2805.
set_option maxHeartbeats 8000000 in
theorem win47 : Below 47 (2 * cap 47) :=
  ofBound (code := 0x53522bd2ab93616b93abab932192a153929392ab539292ab93611312a1aba192615292526b93ab9293aba16bab925300a2935ca59362a5259c652293a59c53651c9ca253a59ca2936513935ca59c9c93a5d3d3a2939c93935ca29c6262528000929886988080989886409292984692c0469898184040585886128646809286528052988058068680868680002eaeae00894989ae26a66666896e8282aec2828942ae89826682ae6e6ea642a6a6aeaea6ae098949828942820249a6c75c87870087479c8e9c4ec79c8f4f8e8e8e1c9c8f87478e4f87879c8e5cc70f0e4f4e878f478f07c74e5c879c878f89a39b498900889b63639b2389889bc888a39b1b89488948a388a3889b5b6388c848889b5b0908495b8988a389498899998787478700438b8399838383834b9943878b991947994b5987598b8343878799830b4b475907838b8b0383878b6162a2a19191430091835183222183a1a1435151a283a1a2a29161a1a11143a19161838391a2a18383a291038362626ba3962b966396a40063242396ab9696d6a3a4a3a4a4a4961664a3abab6463566496a456966ba3aba3a4aba36bab56942d94a3ad639d946300a3236d545d54ad1d6da39dad549da394146d9dad639d9d945d949da3a394a394945da3adada69195664e91955126a600669191958e8e8e51515555558e661595958e11a68e0ece4ea691a6958e914e9191958ea6a6659066e529909026256600a5a5a5a59065a56990a9a5a966a665a5d0a610a6a6a9a5a6a96969a950d0905050a9a6a72d4081ad81a727806da7ad0067818181a76da741ad80404081a76d8067a78081a78080c0418081804180678101002e94946e8d8da727ae54a79467008d544d94a7a7cd8d548d8d94146e6e67a74dcd0dae94aeae4d948d8d9467aea7a78a9d8a9a4f8a8a9d8f5d9a9d9a8f008a8f1d8f4a1a9a9a9d4f5a9dca4a8a9a0f8f4f5d4a0a9a8f8f8a9a9a5d5a5a8f9484948484c44b948b54859485548b004594448b848b54444b9414858b84848b4585840b4b85848b8505048b444584535346938586938dc5938586854d8d4500c593468553868d8d9385138686464d450d858586854dc5060585868645868c658cc38ca54343a5258c65838320a5c300a5a06083a54ca0a065a54c8343604ca00c8360c38c83838c8c0383a08cad2dc4842a91aa51916d51ad6d91aa44adad005184adaa44aa91846dc411846a6aaa848491aa846a9184049144ad848a9146a991298a5191a9516991914a8a468a51008aa986a98a91c6864a11468a91868a4a0a6969a90686918686a98682819542a081958182a0558241c12081816082a000555582a0159595a095426081a0a0a0604195818241428202018153539593a84828a895935588938895a853a8938855005548a81595139395a88895488868a88808689393886895958894942c874787479495545594ac549554ac9487ac555500acac1514956c95ac878794ac87ac4795076c94948795876c8c80408484488880808c8c8840888c44884c448884488000408884884c8484804c480c808c8808c08084048c448000a68040664fa64b8026a66666408f4f4b8f8f8f8b8f8b804000a68bc080a6a60f8f4f800b4ba6808b808b808ba680009999589a989959a4649824a49a985a98999aa4a41a191899a400585998649a9a6499a4999a985958989a9a995a5a98616558a198a59861a5259865a121a51f9f659fd89898189f9f5800a198a1a5a19f61a55f9f98a158985f5fa19f9f982e2d9e6ead9959adae6d99ad6d6ed99e1ead6d9e99199999d959ad006ead9e9e9e5eae99aeae59995e5ead99ae9ead2eae2c6e8c8a8aaeae8c8ccaac6e4a8aac4cca4a8aae6c4c8aacac6e008aac8a4cae0c4a0aae8cac6c8c8c8caeca6ca75c9ba45c5ba727649c249b67679b9c9ba71c1ba4a4a49ca464a79c9b009b9c64a7a49b5b9b9b9c5ba45c679ca7a782a34642c26343436363a323838382824643824642838682a382a386868300c2c38683838682a383068642030282868daa96962a8d968d56a09696964d20964d606aa0608daa8d16a08d8da0aacd006a0da05660aa4d6a8d8daaa0a0a0568caa8ca42ac5aaa4648c24a485c58c45454c6aa485a4a44ca46485854c64c56a00850c858c858c6a8505858cc5458c619e9ea14f4888618fa1c888a1214f9e1e8f8f888f48a1484f88615ea1a19e0f8f00888f8f88088f5e5e88a1c89e88529d52924e979d9d8e5d4e9d97925d8e8e1d8e929d979217978e9d92128e9d8e0e97009252ce578e924e575d978e578ad68a96968a28a8569f9696969f4a1f9f8a9f4a8a689f9616a85fa84a8aa8569f968a000aa8a8688a5f5f689f9f5652d25292a05b4b9b8ba09b9bcb92204b9b609b1b608b92924ba08b92125b9b6092a0520b009b9b8b5b8b8b8ba0a08b6b81872b472947816ba9ab6941ab818181c18769418747a9ab8187ababa9a98781a9c187a9006907a941ab876b01818d9997a98d29598da9a99969974d8d974d979769991999178d598d5997a9a94d970d5799a96900998d8d579997a95789aa58492a4928a8899898898998aa98c9a86a89896818c9a85858a898aaa86a6aaaaa68a80989009889aa688949989e9e2c90db5b909090909b50ac9e9b9e1e909b1b909e6cacacacac5e6c5b109e9e5eac9b5b9b9bac005e9050509e6c9e819e814e819f818e9f4ec1419e811f1e8e8e9e419e9f8e9f815f5e8e8e9e8e0e5e4e5f9f419e815e005fc1810181825c97425c979f9c829c9c82979f821f9f971c9c42979f1797825f9c975c429c9797575f9f82579c825f0082028257a79d9090a8902827905da75067675da8901da7909068a89da8a89da89d67109d9da75d689da8a86850d0900050a7a76b84902b849090906b909a509aab5a44909044901a9a9a44ab5a84abab84109ac4c484849a6b84ab50840450005a848962a2498549896289a2858922a25a45459aa2891a9a89a2a25a8585c5a29a9a458585859a098949850585a25a0062ac622c969697966256a2969622a29696ac9797aca2976c1716acaca26ca2ac569796575696a257ac6ca257a2976200) (by decide +kernel)

-- 49 vertices. Total for unordered pairs 3078.
set_option maxHeartbeats 8000000 in
theorem win49 : Below 49 (2 * cap 49) :=
  ofBound (code := 0x2f55ab952ba3a3aba395af5523af95ab5595636b956f95af6f6315956395aba3aba36b6fa3afaf6bafaba3ab95afaba33000b0979770974c8c9a9757b0704c8c9ab0cc8cb08c1a9a5a17b07097b0cc97979a8c8c0ccc5757b05a9a8c4c8c5a8c9a55950043959494999443838355954394c355955983959919599494151483955999949954838399549994998394038383549ca54300655c9c9c5c4383258b8b438b4ba5a5a51c4bc3838b654b8383839cc365a5a59c830ba5a58ba55c838b0383838b9f879f6500c78e9f878ec7259f8e875f9f1f87a5a58e478e8765875f874e5f4e659f0e8e8ea58e9f87079f9f4ea587474730708d5cc8009c9c5cc89c9cb070888848b088b01c8db0889cb0b0704db08d488d4d880d8d88888d08885cc84d9c88488d9389898693860089865393895e539e4989861e93468686864649939e491346935e865389c9c689099e9e06869393935e898c4c9da8a1a8a10028a8689da85d4c2161619d1d688c8c5d9d8c9da1a19da19d5d9d8c8c0ca1a861a1a8a88c4c8ca18c689ca9805c805c9c290066269c6680a969a9a9a6691ca680a99ca640a640a69ca6a9c0c080698066809c405c80a99ca680009382434393c253a6660026836653438242c2939383a6428382a693838313829382425382838266938282938393030283a6a48aa4a7caa8a4682827008a24a78aa8a7a464a86864a78aa44a8a64a8678a4aa4a78ae4a8a40a8a8aa8a84aa46767a4689757ad2d2cad9090adad97009090ad97ad6c50506dad9790d017adac97ac909710506c90976d5757d06cad97ac6d9090ac5595559b95955ea66666269e00959e959b551e9ea61b9b955ba69b15959e95a65e9e9b9b9b5b669e9e9e9ba65b95a65ea630709d969370535d9653939db000969d96b0931db096b05d9db01670961396935d9d53b09d569693b0969356939393d3568c4c43438181814c8c4383838185008c8185418c838c8183c18545838383458181858c8c0c8345c1414185054c038301819f8989a05fa0492969a0a9899fa9a900201f8969a9a0a0a9c949a05f49895fa0a99f9f8969608909609f899fa9c960a0898882c24ba148a161a142828b8b8b8821006188a1884b428882a14ba1a182824882428882a10b88610882c28b8b8202488b559555ac2c959261a1d2956c55959221610095a19295ac9592a1921595ac12ac92526c92a1a19261a16c5252ac9592acaca4c1a49081812a90a4a46450249041aa81a40050aa648190a490c164aa6a90811050aa9081a4a46a41416a81a48190018163a3599090a3902969a3a9509023a969a9a95000a999991959906399996390591050999069a399a999d099a3a9999090a36babad2dad2b466828a8686da8abada8ab8686a80086868646ada8aba88646abad86c66ba86da8866ba80686ab6dc6ab68a484984b84849884a4a4648b248b848b4ba464988b00585818c44b6484849884a4844444440ba4c48b98588b048b8ba48b6f2f98c247af98af8742828798af87824287879898580058186f87af87828298824287826f82afaf820758c298820247479d982eae9191985d9dae919d985dae9d91ae9d1d9858580018919d6e6e9198115d9d51ae9d9851ae51985891916e9891ae9a5a59869a864699869a9bc65b99c6c69a868659461b1a19009a9b99998646599986999b9a5b9986995a06865b995a9a9a6f2f896565af49898a8a4a258aaf8a49898989a5a5ca6f8aaf008aaf49898a4a65a58a896fa50a098aa5894aafa5afc98963a3804b80a3a38040a3808b8b23458b4b85c063804b80a38b8500a340634585a385a380850b45808b4085058b858b800030702eae5f70a49fa4a4649f2470ae5f9f1f64aeb064b06ea4b0b0006eb05faea49f9faeb0a4a49fb09f9f9fa46edfa4ae8d892eae804d498040ae8089ae80ae49898989ae808d806eae49406e00898dae8d4d8d0d8d8089098d4089804d6e8d800063a3a7a74ea32aa3a727678ea723a7aaa78e6a63aa8ea78eaaaa63a3aa00aa4ea3a70e8e8ea38e6a8e8e6aa34e6767aaa39fc59f865f86469f868f858f9f85455f8f1f868f468686864685455f8f8600854f0f9f4f85854586c59f06058f854f8585888a59c84e488e998a8a4a8a8a8e8888488e8859888e9919594a8a99994e8a0099c80e888e880a8a0888994a4e998848c89da59d65658f5e5d9d8f9e255e5d9e9d8f8f1e1da59e8f5d9d659d9e8f9d4f9d000fa54f9da5a59e9e9e8f8f8fa54f5ecf8d828d90904d9090c242825090909282425250508d8d4290829092924d8212c210008d0d8d82928d828252524d8202908d938491ac2c845384c453916c845384ac916c9391c444ac51849193ac8413ac11ac84004444845193516c939104939391ac6b8454ab842b9484948fc48f84ab84948f8f8f8f6b448f948494949414844f844f0f44004484c4546b948f8f04944fab546f2fa2a28484c42969a2a9af84a92269a9a9a269a9446fa9846fa2af8484a284a98444440084a2a9a2a2c4620462af62a996d6ad2dada0d6a096a09b6d5b56966020a09b966d1b9b9b5bad169b969696a0ada09b9b9b0096a060969b565b6d60a05697579197919197a666662657668545979185a691a6a69751911745a697914511978551c58585005751c585059185a685859757549797942a6194aa9757aaaad42161616aa1aad49794aa179494146aa1979794aa5497a15700a1946a979494a1aa546bab91a0812b81a0aba091c181ab416020a041916ba081519191a0abab91c11181a0516b816051a00041ab8191816001819a5a80ac2c818180409a806c818041ac816c41c0809a1a9a5a9a40ac40acac81819a6c808180c08041009a80ac815a01009c98985c925c2a9c5caa9c9c98aa9292d2526a981c58585818aa9292aa6a12989252aa92d298926a9c980052989c92aa9c968aa29692ca92a28a8a4a8a8a5622929652a2969296ca8a924a16929696124a92528a9262560a8a8a965200a2629262568c4c8d9b4e4d8e4c8c8e9b8e5b8e4c8c9b8e9b8c8d1b8c8e5b8c9b9b4d4e8d4e8d4d0e0d0c5b8e8d8d8e9b8c008c8d8c8daea22e2dadada7a2a727676da7a722e2a7aea2ae6dada76eaeada26e6e67a2aeada7a7ae626da2aea2a2ad62a2006762ae9a5aa7a09a8fa7a0a727678fa7a7a760208f8f8fcf9a1a9a5a9aa0cf8f674fa04f0fa74f9a60a7a0605a8f8f8f67009a9a8887a2a247485ea287a29e875ec7228848871e9e889e478887c7879e879ea2485e9e87886288889e08079e62a262870047968754964794946828a86887a8568794968787966896479487941694149696c7c7948754a85696548707a8569494874700) (by decide +kernel)

set_option maxHeartbeats 8000000 in
theorem allWins {n : ℕ} (lo : 5 ≤ n) (hi : n ≤ 49) (skip : n ≠ 48) :
    Below n (2 * cap n) := by
  by_cases h27 : n < 27
  · by_cases h16 : n < 16
    · by_cases h10 : n < 10
      · by_cases h7 : n < 7
        · by_cases h6 : n < 6
          · have h : n = 5 := by omega
            subst n
            exact win5
          · have h : n = 6 := by omega
            subst n
            exact win6
        · by_cases h8 : n < 8
          · have h : n = 7 := by omega
            subst n
            exact win7
          · by_cases h9 : n < 9
            · have h : n = 8 := by omega
              subst n
              exact win8
            · have h : n = 9 := by omega
              subst n
              exact win9
      · by_cases h13 : n < 13
        · by_cases h11 : n < 11
          · have h : n = 10 := by omega
            subst n
            exact win10
          · by_cases h12 : n < 12
            · have h : n = 11 := by omega
              subst n
              exact win11
            · have h : n = 12 := by omega
              subst n
              exact win12
        · by_cases h14 : n < 14
          · have h : n = 13 := by omega
            subst n
            exact win13
          · by_cases h15 : n < 15
            · have h : n = 14 := by omega
              subst n
              exact win14
            · have h : n = 15 := by omega
              subst n
              exact win15
    · by_cases h21 : n < 21
      · by_cases h18 : n < 18
        · by_cases h17 : n < 17
          · have h : n = 16 := by omega
            subst n
            exact win16
          · have h : n = 17 := by omega
            subst n
            exact win17
        · by_cases h19 : n < 19
          · have h : n = 18 := by omega
            subst n
            exact win18
          · by_cases h20 : n < 20
            · have h : n = 19 := by omega
              subst n
              exact win19
            · have h : n = 20 := by omega
              subst n
              exact win20
      · by_cases h24 : n < 24
        · by_cases h22 : n < 22
          · have h : n = 21 := by omega
            subst n
            exact win21
          · by_cases h23 : n < 23
            · have h : n = 22 := by omega
              subst n
              exact win22
            · have h : n = 23 := by omega
              subst n
              exact win23
        · by_cases h25 : n < 25
          · have h : n = 24 := by omega
            subst n
            exact win24
          · by_cases h26 : n < 26
            · have h : n = 25 := by omega
              subst n
              exact win25
            · have h : n = 26 := by omega
              subst n
              exact win26
  · by_cases h38 : n < 38
    · by_cases h32 : n < 32
      · by_cases h29 : n < 29
        · by_cases h28 : n < 28
          · have h : n = 27 := by omega
            subst n
            exact win27
          · have h : n = 28 := by omega
            subst n
            exact win28
        · by_cases h30 : n < 30
          · have h : n = 29 := by omega
            subst n
            exact win29
          · by_cases h31 : n < 31
            · have h : n = 30 := by omega
              subst n
              exact win30
            · have h : n = 31 := by omega
              subst n
              exact win31
      · by_cases h35 : n < 35
        · by_cases h33 : n < 33
          · have h : n = 32 := by omega
            subst n
            exact win32
          · by_cases h34 : n < 34
            · have h : n = 33 := by omega
              subst n
              exact win33
            · have h : n = 34 := by omega
              subst n
              exact win34
        · by_cases h36 : n < 36
          · have h : n = 35 := by omega
            subst n
            exact win35
          · by_cases h37 : n < 37
            · have h : n = 36 := by omega
              subst n
              exact win36
            · have h : n = 37 := by omega
              subst n
              exact win37
    · by_cases h43 : n < 43
      · by_cases h40 : n < 40
        · by_cases h39 : n < 39
          · have h : n = 38 := by omega
            subst n
            exact win38
          · have h : n = 39 := by omega
            subst n
            exact win39
        · by_cases h41 : n < 41
          · have h : n = 40 := by omega
            subst n
            exact win40
          · by_cases h42 : n < 42
            · have h : n = 41 := by omega
              subst n
              exact win41
            · have h : n = 42 := by omega
              subst n
              exact win42
      · by_cases h46 : n < 46
        · by_cases h44 : n < 44
          · have h : n = 43 := by omega
            subst n
            exact win43
          · by_cases h45 : n < 45
            · have h : n = 44 := by omega
              subst n
              exact win44
            · have h : n = 45 := by omega
              subst n
              exact win45
        · by_cases h47 : n < 47
          · have h : n = 46 := by omega
            subst n
            exact win46
          · by_cases h49 : n < 49
            · have h : n = 47 := by omega
              subst n
              exact win47
            · have h : n = 49 := by omega
              subst n
              exact win49

end CarbonNext

theorem OMA.graphWitnesses : OMA.R_chemical_graph_minimum_wiener_index_four_regular_R1_H1_R2.H2 := by
  intro n lo hi skip
  obtain ⟨H,hc,hw⟩ := UpperBridgeNext.below (by omega) (CarbonNext.allWins lo hi skip)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hw
  refine ⟨H,hc,?_⟩
  unfold CarbonNext.cap at hw
  split_ifs at hw ⊢ <;> omega

namespace CarbonExtended
open Classical

open OMA.S_chemical_graph_minimum_wiener_index_four_regular

theorem remaining (n : ℕ) (hn : 5 ≤ n) (hu : n ≤ 49) (skip : n ≠ 48)
    (G : SimpleGraph (Fin n)) (hc : Chemical G)
    (hmin : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H) :
    (∀ x, G.degree x = 4) ∨ ((n = 47 ∨ n = 49) ∧
      ∃ a b : Fin n, G.Adj a b ∧ G.degree a = 3 ∧ G.degree b = 3 ∧
        ∀ w, w ≠ a → w ≠ b → G.degree w = 4) := by
  classical
  by_cases done : ∀ x, G.degree x = 4
  · exact .inl done
  right
  obtain ⟨x,hne⟩ := not_forall.mp done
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

  · obtain ⟨H,hH,hW⟩ := OMA.graphWitnesses n hn hu skip
    have minW := hmin H hH
    rcases OMA.graphBounds n hn G hc hcl h with ⟨_,hh⟩|⟨hp,hh⟩
    · exfalso
      split_ifs at hh hW <;> omega
    · exact ⟨by split_ifs at hh hW <;> omega,hp⟩
  · have lb := CarbonFinite.lowerFour n hn G hc hcl h
    obtain ⟨H,hH,hW⟩ := CarbonFinite.witnessFour n hn (by omega)
    exact ((not_lt_of_ge (hmin H hH)) (lt_of_lt_of_le hW lb)).elim

theorem regularThrough46 (n : ℕ) (hn : 5 ≤ n) (hu : n ≤ 46)
    (G : SimpleGraph (Fin n)) (hc : Chemical G)
    (hmin : ∀ H : SimpleGraph (Fin n), Chemical H → wiener G ≤ wiener H) :
    ∀ x, G.degree x = 4 := by
  rcases remaining n hn (by omega) (by omega) G hc hmin with h|⟨h,_⟩
  · exact h
  · omega

end CarbonExtended

#print axioms OMA.graphBounds
#print axioms OMA.graphWitnesses
#print axioms CarbonExtended.remaining
#print axioms CarbonExtended.regularThrough46

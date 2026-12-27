import Sunflower
import HullTrace
import Attained

/-! Minimum dimension cases using an open sunflower. -/

namespace NeuralPoly
open Set

/-- The two transversals have equal nonempty traces on the middle petal. -/
def HullTest (C : Code) (t u b a c : Word) : Prop :=
  (trunk C a ∩ trunk C b).Nonempty ∧
  trunk C a ∩ trunk C c = trunk C a ∩ trunk C b ∧
  trunk C b ∩ trunk C c = trunk C a ∩ trunk C b ∧
  trunk C a ∩ trunk C b ∩ trunk C t = ∅ ∧
  trunk C t ∩ trunk C b = trunk C u ∩ trunk C b ∧
  (trunk C a ∩ trunk C t).Nonempty ∧ (trunk C t ∩ trunk C b).Nonempty ∧
  (trunk C c ∩ trunk C u).Nonempty

set_option synthInstance.maxSize 1024 in
instance (C : Code) (t u b a c : Word) : Decidable (HullTest C t u b a c) := by
  unfold HullTest
  infer_instance

theorem hull_lower {C : Code} {t u b a c : Word} (h : HullTest C t u b a c) :
    ∀ d, OpenAt C d → 3 ≤ d := by
  rintro d ⟨U,hr,hv⟩
  have o := common_op fun i => (hv i).1
  have v := common_cv fun i => (hv i).2
  obtain ⟨hg,ha,hb,he,hs,hat,htb,hcu⟩ := h
  let Y := convexHull ℝ (common U t ∪ common U u)
  have trace : Y ∩ common U b = common U t ∩ common U b :=
    hull_trace (o t) (o u) (o b) (v t) (v u) (v b) (pair_same hr hs) (pair_hit hr htb)
  have into : common U t ∪ common U u ⊆ Y := subset_convexHull ℝ _
  have sep : Disjoint (common U a ∩ common U b) Y := by
    apply disjoint_left.mpr
    rintro p hp py
    have pt : p ∈ common U t ∩ common U b := by rw [← trace]; exact ⟨py,hp.2⟩
    exact disjoint_left.mp (triple_avoid hr he) hp pt.1
  obtain ⟨x,xa,xt⟩ := pair_hit hr hat
  obtain ⟨y,yt,yb⟩ := pair_hit hr htb
  obtain ⟨z,zc,zu⟩ := pair_hit hr hcu
  exact open_sunflower (o a) (o b) (o c) ((o t).union (o u)).convexHull
    (v a) (v b) (v c) (convex_convexHull ℝ _) rfl (pair_same hr ha)
    (pair_same hr hb) (pair_hit hr hg) sep
    ⟨x,xa,into (Or.inl xt)⟩ ⟨y,yb,into (Or.inl yt)⟩ ⟨z,zc,into (Or.inr zu)⟩

-- Finite applications
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem petalsA11 : ∀ n, OpenAt codeA11 n → 3 ≤ n :=
  open_lower (t := {0}) (a := {1}) (b := {2}) (c := {3}) (by decide +kernel)

/-- A.1 (1). Open, closed and nondegenerate minima in that order. -/
theorem minimumA11 : VectorIs codeA11 3 2 3 := by
  have lo : ConvexLower codeA11 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_finite jointA11 flatA11 petalsA11 lo.closed_bound

theorem petalsA16 : ∀ n, OpenAt codeA16 n → 3 ≤ n :=
  open_lower (t := {0}) (a := {1}) (b := {2}) (c := {5}) (by decide +kernel)

/-- A.1 (6). Open, closed and nondegenerate minima in that order. -/
theorem minimumA16 : VectorIs codeA16 3 2 3 := by
  have lo : ConvexLower codeA16 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_finite jointA16 flatA16 petalsA16 lo.closed_bound

theorem petalsA110 : ∀ n, OpenAt codeA110 n → 3 ≤ n :=
  hull_lower (t := {0}) (u := {2}) (b := {4}) (a := {1}) (c := {5}) (by decide +kernel)

/-- A.1 (10). Open, closed and nondegenerate minima in that order. -/
theorem minimumA110 : VectorIs codeA110 3 2 3 := by
  have lo : ConvexLower codeA110 2 :=
    helly_lower (a := {0,1,4}) (by decide +kernel) (by decide +kernel)
  exact vector_finite jointA110 flatA110 petalsA110 lo.closed_bound

theorem petalsA24 : ∀ n, OpenAt codeA24 n → 3 ≤ n :=
  open_lower (t := {0}) (a := {1}) (b := {3}) (c := {4,5}) (by decide +kernel)

/-- A.2 (4). Open, closed and nondegenerate minima in that order. -/
theorem minimumA24 : VectorIs codeA24 3 2 3 := by
  have lo : ConvexLower codeA24 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_finite jointA24 flatA24 petalsA24 lo.closed_bound

theorem petalsA25 : ∀ n, OpenAt codeA25 n → 3 ≤ n :=
  open_lower (t := {0}) (a := {1}) (b := {2}) (c := {4}) (by decide +kernel)

/-- A.2 (5). Open, closed and nondegenerate minima in that order. -/
theorem minimumA25 : VectorIs codeA25 3 2 3 := by
  have lo : ConvexLower codeA25 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_finite jointA25 flatA25 petalsA25 lo.closed_bound

theorem petalsA27 : ∀ n, OpenAt codeA27 n → 3 ≤ n :=
  open_lower (t := {0}) (a := {1}) (b := {2}) (c := {3}) (by decide +kernel)

/-- A.2 (7). Open, closed and nondegenerate minima in that order. -/
theorem minimumA27 : VectorIs codeA27 3 2 3 := by
  have lo : ConvexLower codeA27 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_finite jointA27 flatA27 petalsA27 lo.closed_bound

theorem petalsA29 : ∀ n, OpenAt codeA29 n → 3 ≤ n :=
  open_lower (t := {1}) (a := {0}) (b := {3}) (c := {4}) (by decide +kernel)

/-- A.2 (9). Open, closed and nondegenerate minima in that order. -/
theorem minimumA29 : VectorIs codeA29 3 2 3 := by
  have lo : ConvexLower codeA29 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_finite jointA29 flatA29 petalsA29 lo.closed_bound

theorem petalsA35 : ∀ n, OpenAt codeA35 n → 3 ≤ n :=
  open_lower (t := {0}) (a := {2}) (b := {3}) (c := {5}) (by decide +kernel)

/-- A.3 (5). Open, closed and nondegenerate minima in that order. -/
theorem minimumA35 : VectorIs codeA35 3 2 3 := by
  have lo : ConvexLower codeA35 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_finite jointA35 flatA35 petalsA35 lo.closed_bound

theorem petalsA37 : ∀ n, OpenAt codeA37 n → 3 ≤ n :=
  open_lower (t := {0}) (a := {2}) (b := {3}) (c := {4,5}) (by decide +kernel)

theorem petalsA310 : ∀ n, OpenAt codeA310 n → 3 ≤ n :=
  open_lower (t := {0}) (a := {2}) (b := {3}) (c := {4,5}) (by decide +kernel)

/-- A.3 (10). Open, closed and nondegenerate minima in that order. -/
theorem minimumA310 : VectorIs codeA310 3 2 3 := by
  have lo : ConvexLower codeA310 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_finite jointA310 flatA310 petalsA310 lo.closed_bound

theorem petalsB11 : ∀ n, OpenAt codeB11 n → 3 ≤ n :=
  open_lower (t := {0}) (a := {3}) (b := {4}) (c := {5}) (by decide +kernel)

/-- B.1 (1). Open, closed and nondegenerate minima in that order. -/
theorem minimumB11 : VectorIs codeB11 3 2 3 := by
  have lo : ConvexLower codeB11 2 :=
    helly_lower (a := {0,3,4}) (by decide +kernel) (by decide +kernel)
  exact vector_finite jointB11 flatB11 petalsB11 lo.closed_bound

end NeuralPoly

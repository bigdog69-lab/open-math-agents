import Attained
import LowerBase

/-! Dimension vectors from a missing face, an induced cycle, or a closed-cover argument. -/

namespace NeuralPoly
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- A.1 (2). Open, closed and nondegenerate minima in that order. -/
theorem minimumA12 : VectorIs codeA12 2 2 2 := by
  have lo : ConvexLower codeA12 2 :=
    helly_lower (a := {0,1,3}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA12

/-- A.1 (3). Open, closed and nondegenerate minima in that order. -/
theorem minimumA13 : VectorIs codeA13 2 2 2 := by
  have lo : ConvexLower codeA13 2 := cycle_lower
    (a := {0}) (b := {1}) (c := {3}) (e := {2})
    (by decide +kernel)
  exact vector_equal lo jointA13

/-- A.1 (4). Open, closed and nondegenerate minima in that order. -/
theorem minimumA14 : VectorIs codeA14 2 2 2 := by
  have lo : ConvexLower codeA14 2 :=
    helly_lower (a := {0,1,4}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA14

/-- A.1 (5). Open, closed and nondegenerate minima in that order. -/
theorem minimumA15 : VectorIs codeA15 2 2 2 := by
  have lo : ConvexLower codeA15 2 :=
    helly_lower (a := {1,2,3}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA15

/-- A.1 (7). Open, closed and nondegenerate minima in that order. -/
theorem minimumA17 : VectorIs codeA17 2 2 2 := by
  have lo : ConvexLower codeA17 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA17

/-- A.1 (8). Open, closed and nondegenerate minima in that order. -/
theorem minimumA18 : VectorIs codeA18 2 2 2 := by
  have lo : ConvexLower codeA18 2 :=
    helly_lower (a := {0,1,3}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA18

/-- A.1 (9). Open, closed and nondegenerate minima in that order. -/
theorem minimumA19 : VectorIs codeA19 2 2 2 := by
  have lo : ConvexLower codeA19 2 :=
    helly_lower (a := {0,1,3}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA19

/-- A.2 (1). Open, closed and nondegenerate minima in that order. -/
theorem minimumA21 : VectorIs codeA21 2 2 2 := by
  have lo : ConvexLower codeA21 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA21

/-- A.2 (2). Open, closed and nondegenerate minima in that order. -/
theorem minimumA22 : VectorIs codeA22 2 2 2 := by
  have lo : ConvexLower codeA22 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA22

/-- A.2 (3). Open, closed and nondegenerate minima in that order. -/
theorem minimumA23 : VectorIs codeA23 2 2 2 := by
  have lo : ConvexLower codeA23 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA23

/-- A.2 (6). Open, closed and nondegenerate minima in that order. -/
theorem minimumA26 : VectorIs codeA26 2 2 2 := by
  have lo : ConvexLower codeA26 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA26

/-- A.2 (8). Open, closed and nondegenerate minima in that order. -/
theorem minimumA28 : VectorIs codeA28 2 2 2 := by
  have lo : ConvexLower codeA28 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA28

/-- A.2 (10). Open, closed and nondegenerate minima in that order. -/
theorem minimumA210 : VectorIs codeA210 2 2 2 := by
  have lo : ConvexLower codeA210 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA210

/-- A.3 (1). Open, closed and nondegenerate minima in that order. -/
theorem minimumA31 : VectorIs codeA31 2 2 2 := by
  have lo : ConvexLower codeA31 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA31

/-- A.3 (2). Open, closed and nondegenerate minima in that order. -/
theorem minimumA32 : VectorIs codeA32 2 2 2 := by
  have lo : ConvexLower codeA32 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA32

/-- A.3 (3). Open, closed and nondegenerate minima in that order. -/
theorem minimumA33 : VectorIs codeA33 2 2 2 := by
  have lo : ConvexLower codeA33 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA33

theorem noClosedA34 : ∀ d, ¬ ClosedAt codeA34 d := by
  rintro d ⟨V,hr,hv⟩
  exact ClosedCode.noClosedA34 V (fun i => (hv i).1) (fun i => (hv i).2) hr

/-- A.3 (4). Open, closed and nondegenerate minima in that order. -/
theorem minimumA34 : VectorIs codeA34 2 ⊤ ⊤ := by
  have lo : ConvexLower codeA34 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_one lo openA34 noClosedA34

/-- A.3 (6). Open, closed and nondegenerate minima in that order. -/
theorem minimumA36 : VectorIs codeA36 2 2 2 := by
  have lo : ConvexLower codeA36 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA36

/-- A.3 (8). Open, closed and nondegenerate minima in that order. -/
theorem minimumA38 : VectorIs codeA38 2 2 2 := by
  have lo : ConvexLower codeA38 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA38

/-- A.3 (9). Open, closed and nondegenerate minima in that order. -/
theorem minimumA39 : VectorIs codeA39 2 2 2 := by
  have lo : ConvexLower codeA39 2 :=
    helly_lower (a := {0,1,2}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointA39

theorem noClosedB12 : ∀ d, ¬ ClosedAt codeB12 d := by
  rintro d ⟨V,hr,hv⟩
  exact ClosedCode.noClosedB12 V (fun i => (hv i).1) (fun i => (hv i).2) hr

/-- B.1 (2). Open, closed and nondegenerate minima in that order. -/
theorem minimumB12 : VectorIs codeB12 2 ⊤ ⊤ := by
  have lo : ConvexLower codeB12 2 :=
    helly_lower (a := {0,1,4}) (by decide +kernel) (by decide +kernel)
  exact vector_one lo openB12 noClosedB12

/-- B.1 (3). Open, closed and nondegenerate minima in that order. -/
theorem minimumB13 : VectorIs codeB13 2 2 2 := by
  have lo : ConvexLower codeB13 2 :=
    helly_lower (a := {1,3,5}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointB13

/-- B.1 (4). Open, closed and nondegenerate minima in that order. -/
theorem minimumB14 : VectorIs codeB14 2 2 2 := by
  have lo : ConvexLower codeB14 2 :=
    helly_lower (a := {0,2,3}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointB14

/-- B.1 (5). Open, closed and nondegenerate minima in that order. -/
theorem minimumB15 : VectorIs codeB15 3 3 3 := by
  have lo : ConvexLower codeB15 3 :=
    helly_lower (a := {0,1,2,3}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointB15

/-- B.1 (6). Open, closed and nondegenerate minima in that order. -/
theorem minimumB16 : VectorIs codeB16 2 2 2 := by
  have lo : ConvexLower codeB16 2 :=
    helly_lower (a := {1,2,3}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointB16

/-- B.1 (7). Open, closed and nondegenerate minima in that order. -/
theorem minimumB17 : VectorIs codeB17 3 3 3 := by
  have lo : ConvexLower codeB17 3 :=
    helly_lower (a := {0,2,3,5}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointB17

/-- B.1 (8). Open, closed and nondegenerate minima in that order. -/
theorem minimumB18 : VectorIs codeB18 3 3 3 := by
  have lo : ConvexLower codeB18 3 :=
    helly_lower (a := {0,1,2,4}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointB18

/-- B.1 (9). Open, closed and nondegenerate minima in that order. -/
theorem minimumB19 : VectorIs codeB19 3 3 3 := by
  have lo : ConvexLower codeB19 3 :=
    helly_lower (a := {0,1,2,3}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointB19

/-- B.1 (10). Open, closed and nondegenerate minima in that order. -/
theorem minimumB110 : VectorIs codeB110 3 3 3 := by
  have lo : ConvexLower codeB110 3 :=
    helly_lower (a := {0,1,2,4}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointB110

/-- B.2 (1). Open, closed and nondegenerate minima in that order. -/
theorem minimumB21 : VectorIs codeB21 2 2 2 := by
  have lo : ConvexLower codeB21 2 :=
    helly_lower (a := {1,3,4}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointB21

/-- B.2 (2). Open, closed and nondegenerate minima in that order. -/
theorem minimumB22 : VectorIs codeB22 2 2 2 := by
  have lo : ConvexLower codeB22 2 :=
    helly_lower (a := {1,3,4}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointB22

theorem noClosedB23 : ∀ d, ¬ ClosedAt codeB23 d := by
  rintro d ⟨V,hr,hv⟩
  exact ClosedCode.noClosedB23 V (fun i => (hv i).1) (fun i => (hv i).2) hr

/-- B.2 (3). Open, closed and nondegenerate minima in that order. -/
theorem minimumB23 : VectorIs codeB23 3 ⊤ ⊤ := by
  have lo : ConvexLower codeB23 3 :=
    helly_lower (a := {0,1,2,4}) (by decide +kernel) (by decide +kernel)
  exact vector_one lo openB23 noClosedB23

theorem noClosedB24 : ∀ d, ¬ ClosedAt codeB24 d := by
  rintro d ⟨V,hr,hv⟩
  exact ClosedCode.noClosedB24 V (fun i => (hv i).1) (fun i => (hv i).2) hr

/-- B.2 (5). Open, closed and nondegenerate minima in that order. -/
theorem minimumB25 : VectorIs codeB25 2 2 2 := by
  have lo : ConvexLower codeB25 2 :=
    helly_lower (a := {1,3,4}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointB25

/-- B.2 (6). Open, closed and nondegenerate minima in that order. -/
theorem minimumB26 : VectorIs codeB26 3 3 3 := by
  have lo : ConvexLower codeB26 3 :=
    helly_lower (a := {0,2,3,4}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointB26

theorem noClosedB27 : ∀ d, ¬ ClosedAt codeB27 d := by
  rintro d ⟨V,hr,hv⟩
  exact ClosedCode.noClosedB27 V (fun i => (hv i).1) (fun i => (hv i).2) hr

/-- B.2 (8). Open, closed and nondegenerate minima in that order. -/
theorem minimumB28 : VectorIs codeB28 3 3 3 := by
  have lo : ConvexLower codeB28 3 :=
    helly_lower (a := {0,1,3,4}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointB28

theorem noClosedB29 : ∀ d, ¬ ClosedAt codeB29 d := by
  rintro d ⟨V,hr,hv⟩
  exact ClosedCode.noClosedB29 V (fun i => (hv i).1) (fun i => (hv i).2) hr

/-- B.2 (9). Open, closed and nondegenerate minima in that order. -/
theorem minimumB29 : VectorIs codeB29 3 ⊤ ⊤ := by
  have lo : ConvexLower codeB29 3 :=
    helly_lower (a := {0,1,3,4}) (by decide +kernel) (by decide +kernel)
  exact vector_one lo openB29 noClosedB29

/-- B.2 (10). Open, closed and nondegenerate minima in that order. -/
theorem minimumB210 : VectorIs codeB210 2 2 2 := by
  have lo : ConvexLower codeB210 2 :=
    helly_lower (a := {1,3,4}) (by decide +kernel) (by decide +kernel)
  exact vector_equal lo jointB210

end NeuralPoly

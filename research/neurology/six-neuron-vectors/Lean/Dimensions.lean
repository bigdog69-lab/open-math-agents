import UnionCase
import RimCases

/-! The open, closed and nondegenerate dimensions for every code in the two
printed appendices of Ruys de Perez, Matusevich and Shiu (2108.04995v2).
The order agrees with dimensions.csv. The symbol ⊤ denotes impossibility
in every finite dimension. The exact finite word lists are in Examples.lean.
-/
namespace NeuralPoly

set_option maxHeartbeats 2000000 in
theorem all_dimensions :
    VectorIs codeA11 3 2 3 ∧
    VectorIs codeA12 2 2 2 ∧
    VectorIs codeA13 2 2 2 ∧
    VectorIs codeA14 2 2 2 ∧
    VectorIs codeA15 2 2 2 ∧
    VectorIs codeA16 3 2 3 ∧
    VectorIs codeA17 2 2 2 ∧
    VectorIs codeA18 2 2 2 ∧
    VectorIs codeA19 2 2 2 ∧
    VectorIs codeA110 3 2 3 ∧
    VectorIs codeA21 2 2 2 ∧
    VectorIs codeA22 2 2 2 ∧
    VectorIs codeA23 2 2 2 ∧
    VectorIs codeA24 3 2 3 ∧
    VectorIs codeA25 3 2 3 ∧
    VectorIs codeA26 2 2 2 ∧
    VectorIs codeA27 3 2 3 ∧
    VectorIs codeA28 2 2 2 ∧
    VectorIs codeA29 3 2 3 ∧
    VectorIs codeA210 2 2 2 ∧
    VectorIs codeA31 2 2 2 ∧
    VectorIs codeA32 2 2 2 ∧
    VectorIs codeA33 2 2 2 ∧
    VectorIs codeA34 2 ⊤ ⊤ ∧
    VectorIs codeA35 3 2 3 ∧
    VectorIs codeA36 2 2 2 ∧
    VectorIs codeA37 3 3 3 ∧
    VectorIs codeA38 2 2 2 ∧
    VectorIs codeA39 2 2 2 ∧
    VectorIs codeA310 3 2 3 ∧
    VectorIs codeB11 3 2 3 ∧
    VectorIs codeB12 2 ⊤ ⊤ ∧
    VectorIs codeB13 2 2 2 ∧
    VectorIs codeB14 2 2 2 ∧
    VectorIs codeB15 3 3 3 ∧
    VectorIs codeB16 2 2 2 ∧
    VectorIs codeB17 3 3 3 ∧
    VectorIs codeB18 3 3 3 ∧
    VectorIs codeB19 3 3 3 ∧
    VectorIs codeB110 3 3 3 ∧
    VectorIs codeB21 2 2 2 ∧
    VectorIs codeB22 2 2 2 ∧
    VectorIs codeB23 3 ⊤ ⊤ ∧
    VectorIs codeB24 ⊤ ⊤ ⊤ ∧
    VectorIs codeB25 2 2 2 ∧
    VectorIs codeB26 3 3 3 ∧
    VectorIs codeB27 ⊤ ⊤ ⊤ ∧
    VectorIs codeB28 3 3 3 ∧
    VectorIs codeB29 3 ⊤ ⊤ ∧
    VectorIs codeB210 2 2 2 :=
  ⟨minimumA11, minimumA12, minimumA13, minimumA14, minimumA15,
   minimumA16, minimumA17, minimumA18, minimumA19, minimumA110,
   minimumA21, minimumA22, minimumA23, minimumA24, minimumA25,
   minimumA26, minimumA27, minimumA28, minimumA29, minimumA210,
   minimumA31, minimumA32, minimumA33, minimumA34, minimumA35,
   minimumA36, minimumA37, minimumA38, minimumA39, minimumA310,
   minimumB11, minimumB12, minimumB13, minimumB14, minimumB15,
   minimumB16, minimumB17, minimumB18, minimumB19, minimumB110,
   minimumB21, minimumB22, minimumB23, minimumB24, minimumB25,
   minimumB26, minimumB27, minimumB28, minimumB29, minimumB210⟩

end NeuralPoly

import BaseCPart3

namespace ClusterBaseC

section
namespace Astra2.BenzenoidTerminalCoordinates
open Finset
abbrev CornerClassification : Prop :=
  ∀ (c : Cell) (v : Vertex), v∈corners c ↔ c∈cellsOf v
def oppositeOnCell (a b : ℤ) (u v : Vertex) : Prop :=
  (u=(a,b,true) ∧ v=(a-1,b-1,false)) ∨
  (u=(a-1,b,true) ∧ v=(a,b-1,false)) ∨
  (u=(a,b-1,true) ∧ v=(a-1,b,false)) ∨
  (v=(a,b,true) ∧ u=(a-1,b-1,false)) ∨
  (v=(a-1,b,true) ∧ u=(a,b-1,false)) ∨
  (v=(a,b-1,true) ∧ u=(a-1,b,false))
instance decidableLace (u v : Vertex) : Decidable (lace u v) := by
  unfold lace
  infer_instance
instance decidableOpposite (a b : ℤ) (u v : Vertex) : Decidable (oppositeOnCell a b u v) := by
  unfold oppositeOnCell
  infer_instance
abbrev OriginCorner := {v : Vertex // v∈corners (0,0)}
theorem origins_shared_same_colour_third :
    ∀ u v : OriginCorner,u.val≠v.val→u.val.2.2=v.val.2.2→
      ∃ w : OriginCorner,cellsOf w.val⊆cellsOf u.val∪cellsOf v.val ∧
        w.val≠u.val ∧ w.val≠v.val := by
  decide +kernel
theorem origins_nonadjacent_opposite :
    ∀ u v : OriginCorner,u.val≠v.val→¬lace u.val v.val→u.val.2.2≠v.val.2.2→
      oppositeOnCell 0 0 u.val v.val := by
  decide +kernel
lemma Zz385 (a b : ℤ) (v : Vertex) (hv : v∈corners (a,b)) :
    terminalUntranslate a b v∈corners (0,0) := by
  let E := Zz344 a b
  have he : E (terminalUntranslate a b v)=v := Zz346 a b v
  have hc : Zz337 a b (0,0)=(a,b) := by simp [Zz337]
  apply (Finset.mem_map' E).mp
  rw [←Zz341,hc,he]
  exact hv
lemma terminalLace_translate (a b : ℤ) (u v : Vertex) :
    lace (terminalTranslate a b u) (terminalTranslate a b v) ↔ lace u v := by
  have heq : terminalTranslate a b u≠terminalTranslate a b v ↔ u≠v :=
    ⟨fun h e=>h (congrArg (terminalTranslate a b) e),
      fun h e=>h (Zz345 a b e)⟩
  simp only [lace,Zz339,←Finset.map_inter,Finset.card_map,heq]
theorem shared_same_colour_forces_third (hcorner : CornerClassification) (H : Finset Cell)
    (c : Cell) (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H)
    (hcu : c∈cellsOf u) (hcv : c∈cellsOf v) (hne : u≠v) (hcol : u.2.2=v.2.2) :
    ∃ w : Vertex,cellsOf w⊆H ∧ w≠u ∧ w≠v := by
  rcases c with ⟨a,b⟩
  let U : OriginCorner := ⟨terminalUntranslate a b u,
    Zz385 a b u ((hcorner (a,b) u).mpr hcu)⟩
  let V : OriginCorner := ⟨terminalUntranslate a b v,
    Zz385 a b v ((hcorner (a,b) v).mpr hcv)⟩
  have hU : terminalTranslate a b U.val=u := Zz346 a b u
  have hV : terminalTranslate a b V.val=v := Zz346 a b v
  have hn : U.val≠V.val := fun h=>hne (hU.symm.trans ((congrArg (terminalTranslate a b) h).trans hV))
  have hc : U.val.2.2=V.val.2.2 := hcol
  obtain ⟨W,hsub,hWU,hWV⟩ := origins_shared_same_colour_third U V hn hc
  refine ⟨terminalTranslate a b W.val,?_,?_,?_⟩
  · rw [Zz339]
    intro c hc
    obtain ⟨d,hd,he⟩ := Finset.mem_map.mp hc
    have H := hsub hd
    rw [Finset.mem_union] at H
    rcases H with h|h
    · apply hu
      rw [←hU,Zz339,←he]
      exact Finset.mem_map_of_mem (Zz338 a b) h
    · apply hv
      rw [←hV,Zz339,←he]
      exact Finset.mem_map_of_mem (Zz338 a b) h
  · intro h
    exact hWU (Zz345 a b (h.trans hU.symm))
  · intro h
    exact hWV (Zz345 a b (h.trans hV.symm))
lemma oppositeOnCell_translate (a b : ℤ) (u v : Vertex)
    (h : oppositeOnCell 0 0 u v) :
    oppositeOnCell a b (terminalTranslate a b u) (terminalTranslate a b v) := by
  unfold oppositeOnCell at h ⊢
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [terminalTranslate,sub_eq_add_neg]
theorem two_shared_nonadjacent_opposite (hcorner : CornerClassification)
    (_hup : UpClassification) (_hdown : DownClassification) (H : Finset Cell)
    (a b : ℤ) (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H)
    (hcu : (a,b)∈cellsOf u) (hcv : (a,b)∈cellsOf v)
    (hne : u≠v) (hnot : ¬lace u v)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=u∨w=v) : oppositeOnCell a b u v := by
  have hcol : u.2.2≠v.2.2 := by
    intro h
    obtain ⟨w,hw,hwu,hwv⟩ := shared_same_colour_forces_third hcorner H (a,b) u v hu hv hcu hcv hne h
    exact (huniq w hw).elim hwu hwv
  let U : OriginCorner := ⟨terminalUntranslate a b u,
    Zz385 a b u ((hcorner (a,b) u).mpr hcu)⟩
  let V : OriginCorner := ⟨terminalUntranslate a b v,
    Zz385 a b v ((hcorner (a,b) v).mpr hcv)⟩
  have hU : terminalTranslate a b U.val=u := Zz346 a b u
  have hV : terminalTranslate a b V.val=v := Zz346 a b v
  have hn : U.val≠V.val := fun h=>hne (hU.symm.trans ((congrArg (terminalTranslate a b) h).trans hV))
  have hnl : ¬lace U.val V.val := by
    intro h
    have H := (terminalLace_translate a b U.val V.val).mpr h
    rw [hU,hV] at H
    exact hnot H
  have hc : U.val.2.2≠V.val.2.2 := hcol
  have H := oppositeOnCell_translate a b U.val V.val (origins_nonadjacent_opposite U V hn hnl hc)
  rwa [hU,hV] at H
end Astra2.BenzenoidTerminalCoordinates
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph
theorem shared_same_colour_forces_third (H : Finset Cell) (c : Cell) (u v : Vertex)
    (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (hcu : c∈cellsOf u) (hcv : c∈cellsOf v)
    (hne : u≠v) (hcol : u.2.2=v.2.2) :
    ∃ w : Vertex,cellsOf w⊆H ∧ w≠u ∧ w≠v := by
  exact Astra2.BenzenoidTerminalCoordinates.shared_same_colour_forces_third
    (by intro c v; exact corner_iff c v) H c u v hu hv hcu hcv hne hcol
def oppositeOnCell (a b : ℤ) (u v : Vertex) : Prop :=
  (u=(a,b,true) ∧ v=(a-1,b-1,false)) ∨
  (u=(a-1,b,true) ∧ v=(a,b-1,false)) ∨
  (u=(a,b-1,true) ∧ v=(a-1,b,false)) ∨
  (v=(a,b,true) ∧ u=(a-1,b-1,false)) ∨
  (v=(a-1,b,true) ∧ u=(a,b-1,false)) ∨
  (v=(a,b-1,true) ∧ u=(a-1,b,false))
theorem two_shared_nonadjacent_opposite (H : Finset Cell) (a b : ℤ) (u v : Vertex)
    (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (hcu : (a,b)∈cellsOf u) (hcv : (a,b)∈cellsOf v)
    (hne : u≠v) (hnot : ¬lace u v)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=u∨w=v) : oppositeOnCell a b u v := by
  exact Astra2.BenzenoidTerminalCoordinates.two_shared_nonadjacent_opposite
    (by intro c w; exact corner_iff c w) (by intro x y w; exact lace_up x y w)
    (by intro x y w; exact lace_down x y w) H a b u v hu hv hcu hcv hne hnot huniq
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz002
open scoped SimpleGraph BigOperators
def figureEightAdj (i j : Fin 5) : Prop :=
  i≠j ∧ (i=0∨j=0∨(i=1∧j=2)∨(i=2∧j=1)∨(i=3∧j=4)∨(i=4∧j=3))
end Astra2.Zz002
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.Zz002 (figureEightAdj)
open scoped SimpleGraph
def sharedLeft (a b : ℤ) (k : Fin 3) : Vertex :=
  ![(a,b,true),(a-1,b,true),(a,b-1,true)] k
def sharedRight (a b : ℤ) (k : Fin 3) : Vertex :=
  ![(a-1,b-1,false),(a,b-1,false),(a-1,b,false)] k
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
structure ClusterPartition (base : Fin 3 → Finset Cell) (core : Fin 3 → Cell) (H : Finset Cell) where
  part : Fin 3 → Finset Cell
  graft : ∀ i, GraftedCells (base i) (part i)
  root_mem : ∀ i,core i∈part i
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph
def leftA (a b : ℤ) (k : Fin 3) : ℤ := (sharedLeft a b k).1
def leftB (a b : ℤ) (k : Fin 3) : ℤ := (sharedLeft a b k).2.1
def sharedIndex (k : Fin 3) : Fin 3 := ![2,0,1] k
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz004
open Matrix
theorem det_four_literal (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
    M 0 0*(M 1 1*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 1*M 3 3-M 2 3*M 3 1)+M 1 3*(M 2 1*M 3 2-M 2 2*M 3 1)) -
    M 0 1*(M 1 0*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 2-M 2 2*M 3 0)) +
    M 0 2*(M 1 0*(M 2 1*M 3 3-M 2 3*M 3 1)-M 1 1*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 1-M 2 1*M 3 0)) -
    M 0 3*(M 1 0*(M 2 1*M 3 2-M 2 2*M 3 1)-M 1 1*(M 2 0*M 3 2-M 2 2*M 3 0)+M 1 2*(M 2 0*M 3 1-M 2 1*M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove] <;> ring
end Astra2.Zz004
end
section
namespace Astra2.Zz004
open Matrix
lemma fourier_page_0 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((d1 * ((d2 * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + g) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))))))) + ((-1) * (d1 * ((d2 * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + (g * y)) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))))))))) = (((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) := by
  calc
    _ = (((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) + (((d1 * (d2 * (e ^ 2))) * (v*V-1)) + ((((d1 * d3) * ((J ^ 2) * (g ^ 2))) * (y*Y-1)) + (((((((-2) * d1) * (e * (c ^ 2))) + (((V * d1) * (e * (c ^ 2))) + ((d1 * e) * (v * (c ^ 2))))) + ((((-2) * c) * (d1 * (d3 * g))) + ((((-2) * c) * (d1 * (e * g))) + ((2 * a) * (c * (d1 * g)))))) + ((((Y * c) * (d1 * (d3 * g))) + (((c * d1) * (d3 * (g * y))) + (((-1) * (Y * a)) * (c * (d1 * g))))) + ((((-1) * (a * c)) * (d1 * (g * y))) + (((V * (c * d1)) * (e * (g * y))) + ((Y * (c * d1)) * (e * (g * v))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]
end Astra2.Zz004
end
section
namespace Astra2.Zz004
open Matrix
lemma fourier_page_1 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    (((b + ((-1) * a)) * (((a + ((-1) * b)) * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f))))))))) + ((-1) * ((((-1) * a) + (b * z)) * (((a + ((-1) * (Z * b))) * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f)))))))))))) = ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z)))))))))) := by
  calc
    _ = ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z)))))))))) + ((((((-1) * ((a ^ 2) * (b ^ 2))) + (d3 * (d4 * (b ^ 2)))) + (((V * a) * (e * (b ^ 2))) + (((a * e) * (v * (b ^ 2))) + (((-1) * V) * (v * ((b ^ 2) * (e ^ 2))))))) * (z*Z-1)) + ((((((-1) * ((a ^ 2) * (e ^ 2))) + ((-1) * ((b ^ 2) * (e ^ 2)))) + (((Z * a) * (b * (e ^ 2))) + ((a * b) * (z * (e ^ 2))))) * (v*V-1)) + (((((((((-1) * b) * (d3 * (c ^ 2))) + (((-1) * b) * (d4 * (c ^ 2)))) + ((((-1) * c) * (f * (a ^ 2))) + ((((-1) * c) * (g * (a ^ 2))) + (((-1) * f) * (g * (a ^ 2)))))) + (((((-2) * b) * (e * (c ^ 2))) + (((2 * a) * (b * (c ^ 2))) + ((2 * a) * (e * (c ^ 2))))) + (((W * c) * (f * (a ^ 2))) + (((a * b) * (c * f)) + ((a * b) * (c * g)))))) + (((((a * b) * (f * g)) + ((a * c) * (d3 * g))) + (((a * c) * (d4 * f)) + (((a * c) * (e * f)) + ((a * c) * (e * g))))) + ((((a * e) * (f * g)) + (((b * d3) * (z * (c ^ 2))) + ((b * d4) * (z * (c ^ 2))))) + (((c * g) * (y * (a ^ 2))) + ((((-1) * V) * (a * (e * (c ^ 2)))) + (((-1) * a) * (e * (v * (c ^ 2))))))))) + (((((((-1) * b) * (c * (d3 * g))) + (((-1) * b) * (c * (d4 * f)))) + ((((-1) * b) * (c * (e * f))) + ((((-1) * b) * (c * (e * g))) + (((-1) * b) * (e * (f * g)))))) + (((((-2) * a) * (b * (z * (c ^ 2)))) + (((V * b) * (e * (z * (c ^ 2)))) + ((W * f) * (g * (y * (a ^ 2)))))) + (((b * e) * (v * (z * (c ^ 2)))) + ((((-1) * (W * a)) * (c * (d4 * f))) + (((-1) * (a * c)) * (d3 * (g * y))))))) + (((((W * (b * c)) * (d4 * (f * z))) + ((b * (c * d3)) * (g * (y * z)))) + ((((-1) * (V * W)) * ((a * c) * (e * f))) + ((((-1) * (V * a)) * ((c * e) * (g * y))) + (((-1) * (W * a)) * ((b * c) * (f * z)))))) + (((((-1) * (a * b)) * ((c * g) * (y * z))) + (((V * (W * b)) * ((c * e) * (f * z))) + ((V * (b * c)) * ((e * g) * (y * z))))) + (((((-1) * V) * (W * a)) * ((e * f) * (g * y))) + (((((-1) * W) * (a * b)) * ((f * g) * (y * z))) + (((V * W) * (b * e)) * ((f * g) * (y * z))))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]
end Astra2.Zz004
end
section
namespace Astra2.Zz004
open Matrix
lemma fourier_page_2 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((J * ((c + (f * w)) * (((a + ((-1) * (Z * b))) * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g))))))))))) + (((-1) * J) * ((c + f) * (((a + ((-1) * b)) * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g))))))))))) = ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) := by
  calc
    _ = ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) + (((((((-1) * (J ^ 4)) * ((c ^ 2) * (f ^ 2))) + ((d2 * d4) * ((J ^ 2) * (f ^ 2)))) + ((((-1) * (Y * c)) * (g * ((J ^ 4) * (f ^ 2)))) + ((((-1) * (Y * y)) * ((J ^ 4) * ((f ^ 2) * (g ^ 2)))) + (((-1) * (c * g)) * (y * ((J ^ 4) * (f ^ 2))))))) * (w*W-1)) + (((((((-1) * (J ^ 4)) * ((c ^ 2) * (g ^ 2))) + (((-1) * (J ^ 4)) * ((f ^ 2) * (g ^ 2)))) + ((((-1) * (W * c)) * (f * ((J ^ 4) * (g ^ 2)))) + (((-1) * (c * f)) * (w * ((J ^ 4) * (g ^ 2)))))) * (y*Y-1)) + (((((((((-1) * (f * (c ^ 3))) + ((-1) * (g * (c ^ 3)))) + ((W * (f * (c ^ 3))) + (Y * (g * (c ^ 3))))) + (((a * (b * (c ^ 2))) + (a * (e * (c ^ 2)))) + ((f * ((J ^ 2) * (c ^ 3))) + ((g * ((J ^ 2) * (c ^ 3))) + (((-1) * b) * (d4 * (c ^ 2))))))) + ((((((-1) * b) * (e * (c ^ 2))) + (((-1) * c) * (f * (a ^ 2)))) + ((((-1) * c) * (g * (a ^ 2))) + (((-1) * d2) * (e * (c ^ 2))))) + (((((-1) * f) * (g * (a ^ 2))) + (((-3) * f) * (g * (c ^ 2)))) + ((((-2) * c) * (f * (g ^ 2))) + ((((-2) * c) * (g * (f ^ 2))) + ((W * c) * (f * (g ^ 2)))))))) + ((((((Y * c) * (g * (a ^ 2))) + ((Y * c) * (g * (f ^ 2)))) + (((Z * b) * (d4 * (c ^ 2))) + ((a * b) * (c * f)))) + ((((a * b) * (c * g)) + ((a * b) * (f * g))) + (((a * c) * (d2 * f)) + (((a * c) * (d4 * f)) + ((a * c) * (e * f)))))) + (((((a * c) * (e * g)) + ((a * e) * (f * g))) + (((c * f) * (w * (a ^ 2))) + ((c * f) * (w * (g ^ 2))))) + ((((c * g) * (y * (f ^ 2))) + ((d2 * e) * (v * (c ^ 2)))) + ((((-1) * W) * (f * ((J ^ 2) * (c ^ 3)))) + ((((-1) * Y) * (g * ((J ^ 2) * (c ^ 3)))) + (((-1) * Z) * (a * (b * (c ^ 2)))))))))) + ((((((((-1) * a) * (e * (v * (c ^ 2)))) + (((-1) * b) * (c * (d4 * f)))) + ((((-1) * b) * (c * (e * f))) + (((-1) * b) * (c * (e * g))))) + (((((-1) * b) * (e * (f * g))) + (((-1) * c) * (d2 * (e * f)))) + ((((-2) * c) * (d2 * (d4 * f))) + (((2 * c) * (f * ((J ^ 2) * (g ^ 2)))) + ((2 * c) * (g * ((J ^ 2) * (f ^ 2)))))))) + (((((3 * f) * (g * ((J ^ 2) * (c ^ 2)))) + ((W * Y) * (f * (g * (c ^ 2))))) + (((W * c) * (d2 * (d4 * f))) + ((W * f) * (g * (y * (c ^ 2)))))) + ((((Y * f) * (g * (w * (a ^ 2)))) + ((Y * f) * (g * (w * (c ^ 2))))) + (((Z * b) * (e * (v * (c ^ 2)))) + (((c * d2) * (d4 * (f * w))) + (((-1) * (W * c)) * (f * ((J ^ 2) * (g ^ 2))))))))) + (((((((-1) * (Y * c)) * (g * ((J ^ 2) * (f ^ 2)))) + (((-1) * (a * c)) * (d2 * (f * w)))) + ((((-1) * (a * c)) * (d4 * (f * w))) + (((-1) * (c * f)) * (w * ((J ^ 2) * (g ^ 2)))))) + (((((-1) * (c * g)) * (y * ((J ^ 2) * (f ^ 2)))) + ((Z * (b * c)) * (d4 * (f * w)))) + (((c * (d2 * e)) * (f * (v * w))) + ((((-1) * (W * Y)) * ((f * g) * ((J ^ 2) * (c ^ 2)))) + (((-1) * (W * f)) * ((g * y) * ((J ^ 2) * (c ^ 2)))))))) + ((((((-1) * (Y * Z)) * ((a * b) * (c * g))) + (((-1) * (Y * a)) * ((c * e) * (g * v)))) + ((((-1) * (Y * f)) * ((g * w) * ((J ^ 2) * (c ^ 2)))) + ((((-1) * (Z * a)) * ((b * c) * (f * w))) + (((-1) * (a * c)) * ((e * f) * (v * w)))))) + ((((Y * (Z * b)) * ((c * e) * (g * v))) + ((Z * (b * c)) * ((e * f) * (v * w)))) + (((((-1) * Y) * (Z * a)) * ((b * f) * (g * w))) + (((((-1) * Y) * (a * e)) * ((f * g) * (v * w))) + (((Y * Z) * (b * e)) * ((f * g) * (v * w)))))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]
end Astra2.Zz004
end
section
namespace Astra2.Zz004
open Matrix
lemma fourier_page_3 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((J * (c * (((a + ((-1) * b)) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f)))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g)))))))))) + (((-1) * J) * (c * (((a + ((-1) * (Z * b))) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g)))))))))))) = ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))) := by
  calc
    _ = ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))) + ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (a * (b * (c ^ 2))))) + (((a * (e * (c ^ 2))) + (f * (g * (c ^ 2)))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3)))))) + ((((((-1) * b) * (d3 * (c ^ 2))) + (((-1) * b) * (e * (c ^ 2)))) + ((((-1) * d2) * (e * (c ^ 2))) + (((-1) * f) * ((J ^ 2) * (c ^ 3))))) + (((((-1) * g) * ((J ^ 2) * (c ^ 3))) + ((V * d2) * (e * (c ^ 2)))) + (((W * f) * ((J ^ 2) * (c ^ 3))) + ((Y * g) * ((J ^ 2) * (c ^ 3))))))) + (((((Z * b) * (d3 * (c ^ 2))) + (((a * c) * (d2 * f)) + ((a * c) * (d3 * g)))) + (((((-1) * V) * (a * (e * (c ^ 2)))) + (((-1) * Z) * (a * (b * (c ^ 2))))) + ((((-1) * b) * (c * (d3 * g))) + (((-1) * c) * (d2 * (e * f)))))) + ((((((-1) * f) * (g * ((J ^ 2) * (c ^ 2)))) + ((V * Z) * (b * (e * (c ^ 2))))) + ((((-1) * (W * Y)) * (f * (g * (c ^ 2)))) + (((-1) * (W * a)) * (c * (d2 * f))))) + (((((-1) * (Y * a)) * (c * (d3 * g))) + ((V * (W * c)) * (d2 * (e * f)))) + (((W * (Y * f)) * (g * ((J ^ 2) * (c ^ 2)))) + ((Y * (Z * b)) * (c * (d3 * g)))))))) * (J^2+1)) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]
end Astra2.Zz004
end
section
namespace Astra2.Zz004
open Matrix
theorem four_terminal_fourier (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    (!![d1, a - b, -J * (c + f), -J * c;
      a - b, d2, -J * c, -J * (c + g);
      -J * (c + f), -J * c, d3, a - e;
      -J * c, -J * (c + g), a - e, d4] : Matrix (Fin 4) (Fin 4) ℂ).det -
    (!![d1, a - b * z, -J * (c + f * w), -J * c;
      -Z * b + a, d2, -J * c, -J * (c + g * y);
      -J * (W * f + c), -J * c, d3, a - e * v;
      -J * c, -J * (Y * g + c), -V * e + a, d4] : Matrix (Fin 4) (Fin 4) ℂ).det =
    (c * g * (a ^ 2 - a * d1 - a * d3 + d1 * d3 + f ^ 2)) * (2 - y - Y) +
    (f * g * (a ^ 2 + c ^ 2)) * (2 - Y * w - W * y) +
    (c * f * (a ^ 2 - a * d2 - a * d4 + d2 * d4 + g ^ 2)) * (2 - w - W) +
    (-c * e * g * (a - d1)) * (2 - Y * v - V * y) +
    (-e * (a ^ 3 + a * b ^ 2 + 2 * a * c ^ 2 - a * d1 * d2 - c ^ 2 * d1 - c ^ 2 * d2)) * (2 - v - V) +
    (-a * e * f * g) * (2 - Y * v * w - V * W * y) +
    (-c * e * f * (a - d2)) * (2 - v * w - V * W) +
    (b * c * e * f) * (2 - V * W * z - Z * v * w) +
    (b * e * f * g) * (2 - V * W * y * z - Y * Z * v * w) +
    (b * e * (a ^ 2 + c ^ 2)) * (2 - V * z - Z * v) +
    (b * c * e * g) * (2 - V * y * z - Y * Z * v) +
    (-b * c * f * (a - d4)) * (2 - W * z - Z * w) +
    (-a * b * f * g) * (2 - W * y * z - Y * Z * w) +
    (-b * (a ^ 3 + 2 * a * c ^ 2 - a * d3 * d4 + a * e ^ 2 - c ^ 2 * d3 - c ^ 2 * d4)) * (2 - z - Z) +
    (-b * c * g * (a - d3)) * (2 - y * z - Y * Z) +
    (b * e * (a ^ 2 + c ^ 2)) * (2 - v * z - V * Z) := by
  rw [det_four_literal,det_four_literal]
  change ( (d1)*((d2)*((d3)*(d4)-(a - e)*(a - e))-(-J * c)*((-J * c)*(d4)-(a - e)*(-J * (c + g)))+(-J * (c + g))*((-J * c)*(a - e)-(d3)*(-J * (c + g)))) - (a - b)*((a - b)*((d3)*(d4)-(a - e)*(a - e))-(-J * c)*((-J * (c + f))*(d4)-(a - e)*(-J * c))+(-J * (c + g))*((-J * (c + f))*(a - e)-(d3)*(-J * c))) + (-J * (c + f))*((a - b)*((-J * c)*(d4)-(a - e)*(-J * (c + g)))-(d2)*((-J * (c + f))*(d4)-(a - e)*(-J * c))+(-J * (c + g))*((-J * (c + f))*(-J * (c + g))-(-J * c)*(-J * c))) - (-J * c)*((a - b)*((-J * c)*(a - e)-(d3)*(-J * (c + g)))-(d2)*((-J * (c + f))*(a - e)-(d3)*(-J * c))+(-J * c)*((-J * (c + f))*(-J * (c + g))-(-J * c)*(-J * c)))) - ( (d1)*((d2)*((d3)*(d4)-(a - e * v)*(-V * e + a))-(-J * c)*((-J * c)*(d4)-(a - e * v)*(-J * (Y * g + c)))+(-J * (c + g * y))*((-J * c)*(-V * e + a)-(d3)*(-J * (Y * g + c)))) - (a - b * z)*((-Z * b + a)*((d3)*(d4)-(a - e * v)*(-V * e + a))-(-J * c)*((-J * (W * f + c))*(d4)-(a - e * v)*(-J * c))+(-J * (c + g * y))*((-J * (W * f + c))*(-V * e + a)-(d3)*(-J * c))) + (-J * (c + f * w))*((-Z * b + a)*((-J * c)*(d4)-(a - e * v)*(-J * (Y * g + c)))-(d2)*((-J * (W * f + c))*(d4)-(a - e * v)*(-J * c))+(-J * (c + g * y))*((-J * (W * f + c))*(-J * (Y * g + c))-(-J * c)*(-J * c))) - (-J * c)*((-Z * b + a)*((-J * c)*(-V * e + a)-(d3)*(-J * (Y * g + c)))-(d2)*((-J * (W * f + c))*(-V * e + a)-(d3)*(-J * c))+(-J * c)*((-J * (W * f + c))*(-J * (Y * g + c))-(-J * c)*(-J * c)))) = _
  calc
    _ = ((((d1 * ((d2 * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + g) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))))))) + ((-1) * (d1 * ((d2 * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + (g * y)) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))))))))) + (((b + ((-1) * a)) * (((a + ((-1) * b)) * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f))))))))) + ((-1) * ((((-1) * a) + (b * z)) * (((a + ((-1) * (Z * b))) * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))))))))) + (((J * ((c + (f * w)) * (((a + ((-1) * (Z * b))) * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g))))))))))) + (((-1) * J) * ((c + f) * (((a + ((-1) * b)) * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g))))))))))) + ((J * (c * (((a + ((-1) * b)) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f)))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g)))))))))) + (((-1) * J) * (c * (((a + ((-1) * (Z * b))) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g)))))))))))))) := by ring
    _ = (((((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) + ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z))))))))))) + (((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) + ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))))) := by
      rw [fourier_page_0 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_1 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_2 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_3 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ]
    _ = _ := by ring
end Astra2.Zz004
end
section
namespace Astra2.Zz004
open Astra2.Zz001
lemma rgap_neg (φ : ℝ) : rgap (-φ)=rgap φ := by simp [rgap]
lemma weighted_square_le (k l A B : ℝ) (hk : 1<k) (hl : (k-1)*(l-1)=1) :
    (A+B)^2≤k*A^2+l*B^2 := by
  have hh : 0≤(k-1)*(k*A^2+l*B^2-(A+B)^2) := by
    calc
      _ = ((k-1)*A-B)^2 + ((k-1)*(l-1)-1)*B^2 := by ring
      _ ≥ 0 := by rw [hl,sub_self,zero_mul,add_zero]; exact sq_nonneg _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith))
lemma rgap_weighted_add (k l u v : ℝ) (hk : 1<k) (hl : 1<l)
    (hrel : (k-1)*(l-1)=1) :
    rgap (u+v)≤k*rgap u+l*rgap v := by
  have h (x : ℝ) : rgap x=2*Real.sin (x/2)^2 := by
    have hc := Real.cos_two_mul (x/2)
    have hs := Real.sin_sq_add_cos_sq (x/2)
    rw [show 2*(x/2)=x by ring] at hc
    unfold rgap
    linarith
  rw [h,h,h,show (u+v)/2=u/2+v/2 by ring,Real.sin_add]
  have hw := weighted_square_le k l
      (Real.sin (u/2)*Real.cos (v/2)) (Real.cos (u/2)*Real.sin (v/2)) hk hrel
  have h₁ : (Real.sin (u/2)*Real.cos (v/2))^2≤Real.sin (u/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (v/2)) (sq_nonneg (Real.sin (u/2)))
  have h₂ : (Real.cos (u/2)*Real.sin (v/2))^2≤Real.sin (v/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right (Real.cos_sq_le_one (u/2)) (sq_nonneg (Real.sin (v/2)))
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0≤k)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0≤l)
  linarith
noncomputable def centerA (x : ℝ) : ℝ := x/(1+x)
noncomputable def weightK (x : ℝ) : ℝ := max 2 (1+4/(1+x))
noncomputable def weightL (x : ℝ) : ℝ := weightK x/(weightK x-1)
lemma pair_budget_corner (x a l b e : ℝ) (hx : 0<x) (ha : 0≤a) (hl : 0≤l)
    (hl2 : l≤2) (hcorner : l*a*x≤a*x+x^2/4)
    (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2) :
    l*a*(b+e)≤a*x+b*e := by
  let G (u v : ℝ) := a*x-l*a*(u+v)+u*v
  have g00 : 0≤G 0 0 := by unfold G; simp; positivity
  have g10 : 0≤G (x/2) 0 := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g01 : 0≤G 0 (x/2) := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g11 : 0≤G (x/2) (x/2) := by unfold G; nlinarith only [hcorner]
  have hform : (x/2)^2*G b e =
      (x/2-b)*(x/2-e)*G 0 0 + b*(x/2-e)*G (x/2) 0 +
      (x/2-b)*e*G 0 (x/2) + b*e*G (x/2) (x/2) := by unfold G; ring
  have hh : 0≤(x/2)^2*G b e := by
    rw [hform]
    have h₁ := sub_nonneg.mpr hbb
    have h₂ := sub_nonneg.mpr hee
    positivity
  have hg := nonneg_of_mul_nonneg_right hh (by positivity : 0<(x/2)^2)
  unfold G at hg
  linarith
theorem weight_properties (x : ℝ) (hx : 0<x) :
    1<weightK x ∧ 1<weightL x ∧ weightL x≤2 ∧
    (weightK x-1)*(weightL x-1)=1 ∧ centerA x*weightK x≤2 ∧
    weightL x*centerA x*x≤centerA x*x+x^2/4 := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  have hden : 0<1+x := by linarith
  have hk2 : 2≤k := le_max_left _ _
  have hk : 1<k := by linarith
  have hkm : 0<k-1 := by linarith
  have hrel : (k-1)*(l-1)=1 := by
    change (k-1)*(k/(k-1)-1)=1
    field_simp [ne_of_gt hkm] <;> ring
  have hl : 1<l := by
    unfold l weightL
    exact (lt_div_iff₀ hkm).mpr (by linarith)
  have hl2 : l≤2 := by
    unfold l weightL
    exact (div_le_iff₀ hkm).mpr (by linarith)
  have ha0 : 0≤a := div_nonneg hx.le hden.le
  have ha1 : a≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hak : a*k≤2 := by
    by_cases h : 1+4/(1+x)≤2
    · have h' : k=2 := max_eq_left h
      rw [h']; linarith
    · have h' : k=1+4/(1+x) := max_eq_right (le_of_not_ge h)
      rw [h']; unfold a centerA
      field_simp [ne_of_gt hden]
      nlinarith only [sq_nonneg (x-1/2)]
  have hc : l*a*x≤a*x+x^2/4 := by
    by_cases h : 3≤x
    · have hk' : k=2 := by
        unfold k weightK
        apply max_eq_left
        have hh : 4/(1+x)≤1 := (div_le_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=2 := by unfold l weightL; rw [show weightK x=2 from hk']; norm_num
      rw [hl']
      have hax : a≤x/4 := by
        unfold a centerA
        apply (div_le_iff₀ hden).mpr
        have hp := mul_nonneg hx.le (sub_nonneg.mpr h)
        nlinarith only [hp]
      have hmul := mul_le_mul_of_nonneg_right hax hx.le
      linarith
    · have hk' : k=1+4/(1+x) := by
        unfold k weightK
        apply max_eq_right
        have hh : 1≤4/(1+x) := (le_div_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=(5+x)/4 := by
        unfold l weightL
        rw [show weightK x=1+4/(1+x) from hk']
        field_simp [ne_of_gt hden]
        ring
      rw [hl']
      unfold a centerA
      field_simp [ne_of_gt hden]
      ring_nf
      linarith
  exact ⟨hk,hl,hl2,hrel,hak,hc⟩
theorem adjacent_negative_budget (x b e f g φ ψ η ξ : ℝ)
    (hx : 0<x) (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2)
    (hf : 0≤f) (hg : 0≤g) :
    centerA x*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ + 2*e*f*g*rgap ψ +
      centerA x*x*f*g*rgap (η-ξ) + b*e*f*g*rgap (φ-ψ-η+ξ) := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  let δ := η-ξ
  let ε := φ-ψ-δ
  obtain ⟨hk,hl,hl2,hrel,hak,hcorner⟩ := weight_properties x hx
  have ha : 0≤a := div_nonneg hx.le (by linarith)
  have hl0 : 0<l := by linarith
  have hcapacity := pair_budget_corner x a l b e hx ha hl0.le hl2 hcorner hb hbb he hee
  let h := max 0 (b+e-x/l)
  have hh0 : 0≤h := le_max_left _ _
  have hxl : x/2≤x/l := by
    apply (le_div_iff₀ hl0).mpr
    have hh := mul_le_mul_of_nonneg_left hl2 (by linarith : 0≤x/2)
    linarith
  have hhb : h≤b := max_le hb (by linarith)
  have hhe : h≤e := max_le he (by linarith)
  have hδ : l*(b+e-h)≤x := by
    have hh : b+e-h≤x/l := by have := le_max_right 0 (b+e-x/l); linarith
    have h' := (le_div_iff₀ hl0).mp hh
    simpa [mul_comm] using h'
  have hε : l*a*h≤b*e := by
    by_cases hz : b+e-x/l≤0
    · have hz' : h=0 := max_eq_left hz
      rw [hz',mul_zero]; positivity
    · have hz' : h=b+e-x/l := max_eq_right (le_of_not_ge hz)
      rw [hz']
      have hh : l*a*(b+e-x/l)=l*a*(b+e)-a*x := by
        field_simp [ne_of_gt hl0]
      rw [hh]
      linarith only [hcapacity]
  have haδ : rgap (φ-η+ξ)≤k*rgap φ+l*rgap δ := by
    rw [show φ-η+ξ=φ+(-δ) by unfold δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-δ) hk hl hrel
  have heδ : rgap (ψ+η-ξ)≤k*rgap ψ+l*rgap δ := by
    rw [show ψ+η-ξ=ψ+δ by unfold δ; ring]
    exact rgap_weighted_add k l ψ δ hk hl hrel
  have haε : rgap (φ-η+ξ)≤k*rgap ψ+l*rgap ε := by
    rw [show φ-η+ξ=ψ+ε by unfold ε δ; ring]
    exact rgap_weighted_add k l ψ ε hk hl hrel
  have heε : rgap (ψ+η-ξ)≤k*rgap φ+l*rgap ε := by
    rw [show ψ+η-ξ=φ+(-ε) by unfold ε δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-ε) hk hl hrel
  have ha₁ := mul_le_mul_of_nonneg_left haδ (show 0≤b-h/2 by linarith)
  have he₁ := mul_le_mul_of_nonneg_left heδ (show 0≤e-h/2 by linarith)
  have ha₂ := mul_le_mul_of_nonneg_left haε (show 0≤h/2 by linarith)
  have he₂ := mul_le_mul_of_nonneg_left heε (show 0≤h/2 by linarith)
  have hcombined : b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ) ≤
      k*(b*rgap φ+e*rgap ψ)+l*(b+e-h)*rgap δ+l*h*rgap ε := by
    linarith only [ha₁,he₁,ha₂,he₂]
  have hh := mul_le_mul_of_nonneg_left hcombined (mul_nonneg (mul_nonneg ha hf) hg)
  have hpφ := rgap_nonneg φ
  have hpψ := rgap_nonneg ψ
  have hpδ := rgap_nonneg δ
  have hpε := rgap_nonneg ε
  have hφ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤b*f*g*rgap φ)
  have hψ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤e*f*g*rgap ψ)
  have hδ' := mul_le_mul_of_nonneg_right hδ (by positivity : 0≤a*f*g*rgap δ)
  have hε' := mul_le_mul_of_nonneg_right hε (by positivity : 0≤f*g*rgap ε)
  change a*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ+2*e*f*g*rgap ψ+a*x*f*g*rgap (η-ξ)+b*e*f*g*rgap (φ-ψ-η+ξ)
  rw [show η-ξ=δ from rfl,show φ-ψ-η+ξ=ε by unfold ε δ; ring]
  linarith only [hh,hφ,hψ,hδ',hε']
end Astra2.Zz004
end
section
namespace Astra2.Zz004
open Astra2.Zz001
noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I)
lemma phase_add (u v : ℝ) : phase (u+v)=phase u*phase v := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
lemma phase_zero : phase 0=1 := by simp [phase]
lemma phase_unit (u : ℝ) : phase u*phase (-u)=1 := by
  rw [← phase_add,add_neg_cancel,phase_zero]
lemma phase_re (u : ℝ) : (phase u).re=Real.cos u := by simp [phase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
lemma phase_im (u : ℝ) : (phase u).im=Real.sin u := by simp [phase,Complex.exp_im,Complex.mul_re,Complex.mul_im]
lemma phase_gap (u : ℝ) : (2:ℂ)-phase u-phase (-u)=((2*rgap u:ℝ):ℂ) := by
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.re_ofNat,phase_re,Real.cos_neg,Complex.ofReal_re,rgap]
    ring
  · simp only [Complex.sub_im,Complex.im_ofNat,phase_im,Real.sin_neg,Complex.ofReal_im]
    ring
noncomputable def coreMatrix (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
    !![(d1 : ℂ), (a : ℂ) - (b : ℂ) * phase (φ), -Complex.I * ((c : ℂ) + (f : ℂ) * phase (η)), -Complex.I * (c : ℂ);
      -phase (-φ) * (b : ℂ) + (a : ℂ), (d2 : ℂ), -Complex.I * (c : ℂ), -Complex.I * ((c : ℂ) + (g : ℂ) * phase (ξ));
      -Complex.I * (phase (-η) * (f : ℂ) + (c : ℂ)), -Complex.I * (c : ℂ), (d3 : ℂ), (a : ℂ) - (e : ℂ) * phase (ψ);
      -Complex.I * (c : ℂ), -Complex.I * (phase (-ξ) * (g : ℂ) + (c : ℂ)), -phase (-ψ) * (e : ℂ) + (a : ℂ), (d4 : ℂ)]
noncomputable def gapTable (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) : ℝ :=
    (c * g * (a ^ 2 - a * d1 - a * d3 + d1 * d3 + f ^ 2)) * rgap (ξ) +
    (f * g * (a ^ 2 + c ^ 2)) * rgap (η - ξ) +
    (c * f * (a ^ 2 - a * d2 - a * d4 + d2 * d4 + g ^ 2)) * rgap (η) +
    (-c * e * g * (a - d1)) * rgap (-ξ + ψ) +
    (-e * (a ^ 3 + a * b ^ 2 + 2 * a * c ^ 2 - a * d1 * d2 - c ^ 2 * d1 - c ^ 2 * d2)) * rgap (ψ) +
    (-a * e * f * g) * rgap (η - ξ + ψ) +
    (-c * e * f * (a - d2)) * rgap (η + ψ) +
    (b * c * e * f) * rgap (-η + φ - ψ) +
    (b * e * f * g) * rgap (-η + ξ + φ - ψ) +
    (b * e * (a ^ 2 + c ^ 2)) * rgap (φ - ψ) +
    (b * c * e * g) * rgap (ξ + φ - ψ) +
    (-b * c * f * (a - d4)) * rgap (-η + φ) +
    (-a * b * f * g) * rgap (-η + ξ + φ) +
    (-b * (a ^ 3 + 2 * a * c ^ 2 - a * d3 * d4 + a * e ^ 2 - c ^ 2 * d3 - c ^ 2 * d4)) * rgap (φ) +
    (-b * c * g * (a - d3)) * rgap (ξ + φ) +
    (b * e * (a ^ 2 + c ^ 2)) * rgap (φ + ψ)
theorem four_terminal_real_gap (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) :
    (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det.re -
      (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det.re =
    2*gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ := by
  have H := four_terminal_fourier (a:ℂ) (b:ℂ) (e:ℂ) (c:ℂ) (f:ℂ) (g:ℂ)
    (d1:ℂ) (d2:ℂ) (d3:ℂ) (d4:ℂ)
    (phase φ) (phase (-φ)) (phase ψ) (phase (-ψ))
    (phase η) (phase (-η)) (phase ξ) (phase (-ξ)) Complex.I
    (phase_unit φ) (phase_unit ψ) (phase_unit η) (phase_unit ξ) Complex.I_sq
  have h0 : (2:ℂ)-phase (ξ)-phase (-ξ) = ((2*rgap (ξ):ℝ):ℂ) := by
    exact phase_gap (ξ)
  have h1 : (2:ℂ)-phase (-ξ) * phase (η)-phase (-η) * phase (ξ) = ((2*rgap (η - ξ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (η)=phase (η - ξ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-η) * phase (ξ)=phase (-(η - ξ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η - ξ)
  have h2 : (2:ℂ)-phase (η)-phase (-η) = ((2*rgap (η):ℝ):ℂ) := by
    exact phase_gap (η)
  have h3 : (2:ℂ)-phase (-ξ) * phase (ψ)-phase (-ψ) * phase (ξ) = ((2*rgap (-ξ + ψ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (ψ)=phase (-ξ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (ξ)=phase (-(-ξ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-ξ + ψ)
  have h4 : (2:ℂ)-phase (ψ)-phase (-ψ) = ((2*rgap (ψ):ℝ):ℂ) := by
    exact phase_gap (ψ)
  have h5 : (2:ℂ)-phase (-ξ) * phase (ψ) * phase (η)-phase (-ψ) * phase (-η) * phase (ξ) = ((2*rgap (η - ξ + ψ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (ψ) * phase (η)=phase (η - ξ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-η) * phase (ξ)=phase (-(η - ξ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η - ξ + ψ)
  have h6 : (2:ℂ)-phase (ψ) * phase (η)-phase (-ψ) * phase (-η) = ((2*rgap (η + ψ):ℝ):ℂ) := by
    rw [show phase (ψ) * phase (η)=phase (η + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-η)=phase (-(η + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η + ψ)
  have h7 : (2:ℂ)-phase (-ψ) * phase (-η) * phase (φ)-phase (-φ) * phase (ψ) * phase (η) = ((2*rgap (-η + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (-η) * phase (φ)=phase (-η + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (ψ) * phase (η)=phase (-(-η + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + φ - ψ)
  have h8 : (2:ℂ)-phase (-ψ) * phase (-η) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (ψ) * phase (η) = ((2*rgap (-η + ξ + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (-η) * phase (ξ) * phase (φ)=phase (-η + ξ + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (ψ) * phase (η)=phase (-(-η + ξ + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + ξ + φ - ψ)
  have h9 : (2:ℂ)-phase (-ψ) * phase (φ)-phase (-φ) * phase (ψ) = ((2*rgap (φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (φ)=phase (φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (ψ)=phase (-(φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (φ - ψ)
  have h10 : (2:ℂ)-phase (-ψ) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (ψ) = ((2*rgap (ξ + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (ξ) * phase (φ)=phase (ξ + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (ψ)=phase (-(ξ + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (ξ + φ - ψ)
  have h11 : (2:ℂ)-phase (-η) * phase (φ)-phase (-φ) * phase (η) = ((2*rgap (-η + φ):ℝ):ℂ) := by
    rw [show phase (-η) * phase (φ)=phase (-η + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (η)=phase (-(-η + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + φ)
  have h12 : (2:ℂ)-phase (-η) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (η) = ((2*rgap (-η + ξ + φ):ℝ):ℂ) := by
    rw [show phase (-η) * phase (ξ) * phase (φ)=phase (-η + ξ + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (η)=phase (-(-η + ξ + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + ξ + φ)
  have h13 : (2:ℂ)-phase (φ)-phase (-φ) = ((2*rgap (φ):ℝ):ℂ) := by
    exact phase_gap (φ)
  have h14 : (2:ℂ)-phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) = ((2*rgap (ξ + φ):ℝ):ℂ) := by
    rw [show phase (ξ) * phase (φ)=phase (ξ + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ)=phase (-(ξ + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (ξ + φ)
  have h15 : (2:ℂ)-phase (ψ) * phase (φ)-phase (-ψ) * phase (-φ) = ((2*rgap (φ + ψ):ℝ):ℂ) := by
    rw [show phase (ψ) * phase (φ)=phase (φ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-φ)=phase (-(φ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (φ + ψ)
  rw [h0] at H
  rw [h1] at H
  rw [h2] at H
  rw [h3] at H
  rw [h4] at H
  rw [h5] at H
  rw [h6] at H
  rw [h7] at H
  rw [h8] at H
  rw [h9] at H
  rw [h10] at H
  rw [h11] at H
  rw [h12] at H
  rw [h13] at H
  rw [h14] at H
  rw [h15] at H
  have HH : (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det -
      (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det =
      ((2*gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ:ℝ):ℂ) := by
    convert H using 1
    · congr 1
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coreMatrix,phase_zero] <;> ring
    · unfold gapTable
      push_cast
      ring
  simpa only [Complex.sub_re,Complex.ofReal_re] using congrArg Complex.re HH
end Astra2.Zz004
end
section
namespace Astra2.Zz004
lemma phase_star (u : ℝ) : star (phase u) = phase (-u) := by
  apply Complex.ext
  · simp only [Complex.star_def,Complex.conj_re,phase_re,Real.cos_neg]
  · simp only [Complex.star_def,Complex.conj_im,phase_im,Real.sin_neg]
lemma same_phase_exists (z : ℂ) : ∃ φ : ℝ,z=-(‖z‖:ℂ)*phase φ := by
  refine ⟨Complex.arg (-z),?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg] at H
  change (‖z‖:ℂ)*phase (Complex.arg (-z))= -z at H
  linear_combination H
lemma cross_phase_exists (z : ℂ) : ∃ φ : ℝ,z= -Complex.I*(‖z‖:ℂ)*phase φ := by
  refine ⟨Complex.arg (Complex.I*z),?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I (Complex.I*z)
  rw [norm_mul,Complex.norm_I,one_mul] at H
  change (‖z‖:ℂ)*phase (Complex.arg (Complex.I*z))=Complex.I*z at H
  calc
    _ = -Complex.I*(Complex.I*z) := by rw [←mul_assoc,neg_mul,←pow_two,Complex.I_sq]; ring
    _ = -Complex.I*((‖z‖:ℂ)*phase (Complex.arg (Complex.I*z))) :=
      congrArg (fun q : ℂ => -Complex.I*q) H.symm
    _ = _ := by ring
end Astra2.Zz004
end
section
namespace Astra2.Zz004
open Astra2.Zz001
theorem four_terminal_alignment (x a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ)
    (hx : 0<x) (ha : a=centerA x)
    (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2)
    (hc : 0≤c) (hf : 0≤f) (hg : 0≤g)
    (hd1 : a≤d1) (hd2 : a≤d2) (hd3 : a≤d3) (hd4 : a≤d4)
    (hcc : a^2+c^2=a*x)
    (hφ : 2*f*g≤a*(d3*d4-e^2-a^2)+c^2*(d3+d4-2*a))
    (hψ : 2*f*g≤a*(d1*d2-b^2-a^2)+c^2*(d1+d2-2*a)) :
    (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det.re ≤
      (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det.re := by
  have ha0 : 0≤a := by rw [ha]; unfold centerA; positivity
  have h1 := sub_nonneg.mpr hd1
  have h2 := sub_nonneg.mpr hd2
  have h3 := sub_nonneg.mpr hd3
  have h4 := sub_nonneg.mpr hd4
  have hξ : 0≤c*g*((d1-a)*(d3-a)+f^2)*rgap ξ :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hη : 0≤c*f*((d2-a)*(d4-a)+g^2)*rgap η :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hψξ : 0≤c*e*g*(d1-a)*rgap (-ξ+ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hψη : 0≤c*e*f*(d2-a)*rgap (η+ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hpair1 : 0≤b*c*e*f*rgap (-η+φ-ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hpair2 : 0≤b*e*(a^2+c^2)*rgap (φ-ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hpair3 : 0≤b*c*e*g*rgap (ξ+φ-ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hφη : 0≤b*c*f*(d4-a)*rgap (-η+φ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hφξ : 0≤b*c*g*(d3-a)*rgap (ξ+φ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hφψ : 0≤b*e*(a^2+c^2)*rgap (φ+ψ) :=
    mul_nonneg (by positivity) (rgap_nonneg _)
  have hPφ := mul_nonneg (sub_nonneg.mpr hφ) (show 0≤b*rgap φ by exact mul_nonneg hb (rgap_nonneg _))
  have hPψ := mul_nonneg (sub_nonneg.mpr hψ) (show 0≤e*rgap ψ by exact mul_nonneg he (rgap_nonneg _))
  have hbudget := adjacent_negative_budget x b e f g φ ψ η ξ hx hb hbb he hee hf hg
  rw [← ha] at hbudget
  have hδ : f*g*(a^2+c^2)*rgap (η-ξ)=a*x*f*g*rgap (η-ξ) := by rw [hcc];ring
  have hE : gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ ≥ 0 := by
    unfold gapTable
    rw [hδ,show η-ξ+ψ=ψ+η-ξ by ring,show -η+ξ+φ=φ-η+ξ by ring,
      show φ-η+ξ-ψ=φ-ψ-η+ξ by ring]
    linarith only [hbudget,hξ,hη,hψξ,hψη,hpair1,hpair2,hpair3,hφη,hφξ,hφψ,hPφ,hPψ]
  have H := four_terminal_real_gap a b e c f g d1 d2 d3 d4 φ ψ η ξ
  linarith only [hE,H]
end Astra2.Zz004
end
section
namespace Astra2.Zz004
noncomputable def alignedDet (p q U V c d1 d2 d3 d4 : ℝ) : ℝ :=
  (d1*d2-p^2)*(d3*d4-q^2)+d2*d4*U^2+d1*d3*V^2+(d2*d3+d1*d4)*c^2 -
    2*p*c*(d4*U+d3*V)-2*q*c*(d2*U+d1*V)+
    2*p*q*(U*V+c^2)+(U*V-c^2)^2
theorem alignedDet_eq (p q U V c d1 d2 d3 d4 : ℝ) :
    (!![(d1:ℂ),(p:ℂ),-Complex.I*(U:ℂ),-Complex.I*(c:ℂ);
        (p:ℂ),(d2:ℂ),-Complex.I*(c:ℂ),-Complex.I*(V:ℂ);
        -Complex.I*(U:ℂ),-Complex.I*(c:ℂ),(d3:ℂ),(q:ℂ);
        -Complex.I*(c:ℂ),-Complex.I*(V:ℂ),(q:ℂ),(d4:ℂ)] :
      Matrix (Fin 4) (Fin 4) ℂ).det = (alignedDet p q U V c d1 d2 d3 d4:ℂ) := by
  rw [det_four_literal]
  change
    (d1:ℂ)*((d2:ℂ)*((d3:ℂ)*(d4:ℂ)-(q:ℂ)*(q:ℂ))-
      (-Complex.I*(c:ℂ))*((-Complex.I*(c:ℂ))*(d4:ℂ)-(q:ℂ)*(-Complex.I*(V:ℂ)))+
      (-Complex.I*(V:ℂ))*((-Complex.I*(c:ℂ))*(q:ℂ)-(d3:ℂ)*(-Complex.I*(V:ℂ)))) -
    (p:ℂ)*((p:ℂ)*((d3:ℂ)*(d4:ℂ)-(q:ℂ)*(q:ℂ))-
      (-Complex.I*(c:ℂ))*((-Complex.I*(U:ℂ))*(d4:ℂ)-(q:ℂ)*(-Complex.I*(c:ℂ)))+
      (-Complex.I*(V:ℂ))*((-Complex.I*(U:ℂ))*(q:ℂ)-(d3:ℂ)*(-Complex.I*(c:ℂ)))) +
    (-Complex.I*(U:ℂ))*((p:ℂ)*((-Complex.I*(c:ℂ))*(d4:ℂ)-(q:ℂ)*(-Complex.I*(V:ℂ)))-
      (d2:ℂ)*((-Complex.I*(U:ℂ))*(d4:ℂ)-(q:ℂ)*(-Complex.I*(c:ℂ)))+
      (-Complex.I*(V:ℂ))*((-Complex.I*(U:ℂ))*(-Complex.I*(V:ℂ))-(-Complex.I*(c:ℂ))*(-Complex.I*(c:ℂ)))) -
    (-Complex.I*(c:ℂ))*((p:ℂ)*((-Complex.I*(c:ℂ))*(q:ℂ)-(d3:ℂ)*(-Complex.I*(V:ℂ)))-
      (d2:ℂ)*((-Complex.I*(U:ℂ))*(q:ℂ)-(d3:ℂ)*(-Complex.I*(c:ℂ)))+
      (-Complex.I*(c:ℂ))*((-Complex.I*(U:ℂ))*(-Complex.I*(V:ℂ))-(-Complex.I*(c:ℂ))*(-Complex.I*(c:ℂ)))) = _
  unfold alignedDet
  push_cast
  ring_nf
  simp only [Complex.I_sq,Complex.I_pow_four,mul_one]
  ring
theorem core_aligned_eq (a b e c f g d1 d2 d3 d4 : ℝ) :
    (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det =
      (alignedDet (a-b) (a-e) (c+f) (c+g) c d1 d2 d3 d4 : ℂ) := by
  rw [← alignedDet_eq]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coreMatrix,phase_zero] <;> ring
end Astra2.Zz004
end
section
namespace Astra2.Zz004
theorem Zz332
    (x a c e u v F G f g : ℝ)
    (hx : 0<x) (ha : 0≤a) (hca : a*(1+a)+c^2=x)
    (hu : 0≤u) (hv : 0≤v) (hF : 0≤F) (hG : 0≤G)
    (he : e^2≤u*v) (hf : f^2≤x*F) (hg : g^2≤x*G) :
    2*f*g≤
      a*((1+a+u+F)*(1+a+v+G)-e^2-a^2)+
        c^2*((1+a+u+F)+(1+a+v+G)-2*a) := by
  have huv := mul_nonneg hu (add_nonneg hv hG)
  have huG := mul_nonneg hu hG
  have hvF := mul_nonneg hv hF
  have hFG := mul_nonneg hF hG
  have hsub : 0≤(u+F)*(v+G)-e^2 := by nlinarith only [he,huG,hvF,hFG]
  have hdiag : (1+a)*(F+G) ≤ (1+a+u+F)*(1+a+v+G)-e^2-a^2 := by
    have H := mul_nonneg (by linarith : 0≤1+a) (add_nonneg hu hv)
    nlinarith only [H,hsub,ha]
  have hlin : F+G≤(1+a+u+F)+(1+a+v+G)-2*a := by linarith only [hu,hv]
  have H := mul_le_mul_of_nonneg_left hdiag ha
  have K := mul_le_mul_of_nonneg_left hlin (sq_nonneg c)
  have Hfg : 2*f*g≤x*(F+G) := by nlinarith only [hf,hg,sq_nonneg (f-g)]
  calc
    2*f*g ≤ x*(F+G) := Hfg
    _ = a*((1+a)*(F+G))+c^2*(F+G) := by rw [← hca]; ring
    _ ≤ _ := add_le_add H K
end Astra2.Zz004
end
section
namespace Astra2.Zz004
open Astra2.Zz001
def CrossValid (x : ℝ) (s : SectorData) : Prop :=
  0<s.D ∧ 0≤ s.α ∧ 0≤ s.β ∧ 0≤ s.b ∧
  s.b^2≤x*s.α ∧ s.b^2≤x*s.β
noncomputable def adjacentCore (a c : ℝ) (s e f g : SectorData)
    (φ ψ η ξ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  coreMatrix a s.b e.b c f.b g.b
    (1+a+s.α+f.α) (1+a+s.β+g.α)
    (1+a+e.α+f.β) (1+a+e.β+g.β) φ ψ η ξ
noncomputable def adjacentScore (a c : ℝ) (s e f g : SectorData)
    (φ ψ η ξ : ℝ) : ℝ :=
  s.D*e.D*f.D*g.D*(adjacentCore a c s e f g φ ψ η ξ).det.re
noncomputable def alignedScore (a c : ℝ) (s e f g : SectorData) : ℝ :=
  s.D*e.D*f.D*g.D*alignedDet (a-s.b) (a-e.b) (c+f.b) (c+g.b) c
    (1+a+s.α+f.α) (1+a+s.β+g.α)
    (1+a+e.α+f.β) (1+a+e.β+g.β)
theorem alignedScore_eq (a c : ℝ) (s e f g : SectorData) :
    adjacentScore a c s e f g 0 0 0 0 = alignedScore a c s e f g := by
  unfold adjacentScore adjacentCore alignedScore
  rw [core_aligned_eq,Complex.ofReal_re]
theorem adjacentScore_align (x a c : ℝ) (s e f g : SectorData) (φ ψ η ξ : ℝ)
    (hx : 0<x) (ha : a=centerA x) (hc : 0≤c) (hcc : a^2+c^2=a*x)
    (hs : s.Valid x) (he : e.Valid x) (hf : CrossValid x f) (hg : CrossValid x g) :
    adjacentScore a c s e f g φ ψ η ξ ≤ alignedScore a c s e f g := by
  obtain ⟨hDs,hsα,hsβ,hsb,hsh,_,_,hsP⟩ := hs
  obtain ⟨hDe,heα,heβ,heb,heh,_,_,heP⟩ := he
  obtain ⟨hDf,hfα,hfβ,hfb,hfA,hfB⟩ := hf
  obtain ⟨hDg,hgα,hgβ,hgb,hgA,hgB⟩ := hg
  have ha0 : 0≤a := by rw [ha]; unfold centerA; positivity
  have haq : a*(1+x)=x := by
    rw [ha]; unfold centerA
    field_simp [show 1+x≠0 by linarith]
  have hca : a*(1+a)+c^2=x := by linarith only [haq,hcc]
  have hφ := Zz332 x a c e.b e.α e.β f.β g.β f.b g.b
    hx ha0 hca heα heβ hfβ hgβ heP hfB hgB
  have hψ := Zz332 x a c s.b s.α s.β f.α g.α f.b g.b
    hx ha0 hca hsα hsβ hfα hgα hsP hfA hgA
  rw [← alignedScore_eq]
  unfold adjacentScore adjacentCore
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact four_terminal_alignment x a s.b e.b c f.b g.b
    (1+a+s.α+f.α) (1+a+s.β+g.α)
    (1+a+e.α+f.β) (1+a+e.β+g.β) φ ψ η ξ
    hx ha hsb (by linarith) heb (by linarith) hc hfb hgb
    (by linarith) (by linarith) (by linarith) (by linarith) hcc hφ hψ
end Astra2.Zz004
end
section
namespace Astra2.Zz004
open Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder
theorem Zz066 (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    S.det = (((S 0 0).re*(S 1 1).re+‖S 0 1‖^2:ℝ):ℂ) := by
  have H10 : S 1 0= -star (S 0 1) := by
    calc
      _ = star (star (S 1 0)) := by simp
      _ = _ := by rw [hskew,star_neg]
  rw [Matrix.det_fin_two,H10,mul_neg,sub_neg_eq_add,Complex.star_def,Complex.mul_conj,
    Zz191 _ (hdiag 0),Zz191 _ (hdiag 1),Complex.normSq_eq_norm_sq]
  push_cast
  rfl
lemma cross_two_det_re (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    S.det.re=(S 0 0).re*(S 1 1).re+‖S 0 1‖^2 := by
  rw [Zz066 S hdiag hskew,Complex.ofReal_re]
end Astra2.Zz004
end
section
namespace Astra2.Zz004
open Matrix
open scoped Matrix ComplexOrder
theorem inverse_gram_both {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : IsUnit D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ)) :
    D⁻¹+(D⁻¹)ᴴ=D⁻¹*(D⁻¹)ᴴ+D⁻¹*(D⁻¹)ᴴ ∧
    D⁻¹+(D⁻¹)ᴴ=(D⁻¹)ᴴ*D⁻¹+(D⁻¹)ᴴ*D⁻¹ := by
  let R := D⁻¹
  have hRD : R*D=1 := Matrix.nonsing_inv_mul D hD
  have hDR : D*R=1 := Matrix.mul_nonsing_inv D hD
  have hDR' : Dᴴ*Rᴴ=1 := by
    have H := congrArg Matrix.conjTranspose hRD
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using H
  have hRD' : Rᴴ*Dᴴ=1 := by
    have H := congrArg Matrix.conjTranspose hDR
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using H
  change R+Rᴴ=R*Rᴴ+R*Rᴴ ∧ R+Rᴴ=Rᴴ*R+Rᴴ*R
  constructor
  · calc
      R+Rᴴ = R*(D+Dᴴ)*Rᴴ := by rw [mul_add,add_mul,hRD,one_mul,mul_assoc R Dᴴ Rᴴ,hDR',mul_one,add_comm]
      _ = _ := by rw [hreal,mul_add,mul_one,add_mul]
  · calc
      R+Rᴴ = Rᴴ*(D+Dᴴ)*R := by rw [mul_add,add_mul,hRD',one_mul,mul_assoc Rᴴ D R,hDR,mul_one,add_comm]
      _ = _ := by rw [hreal,mul_add,mul_one,add_mul]
lemma row_gram_re {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) (i : ι) :
    ((R*Rᴴ) i i).re = ∑ j, ‖R i j‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
lemma col_gram_re {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) (i : ι) :
    ((Rᴴ*R) i i).re = ∑ j, ‖R j i‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
theorem Zz064 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : IsUnit D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ)) (i j : ι) :
    ‖D⁻¹ i j‖^2 ≤ (D⁻¹ i i).re ∧
      ‖D⁻¹ i j‖^2 ≤ (D⁻¹ j j).re := by
  let R := D⁻¹
  obtain ⟨hrow,hcol⟩ := inverse_gram_both D hD hreal
  have hr := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hrow
  have hc := congrArg (fun M : Matrix ι ι ℂ => (M j j).re) hcol
  change (R i i + Rᴴ i i).re = ((R*Rᴴ) i i+(R*Rᴴ) i i).re at hr
  change (R j j + Rᴴ j j).re = ((Rᴴ*R) j j+(Rᴴ*R) j j).re at hc
  simp only [Complex.add_re,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re,
    row_gram_re] at hr
  simp only [Complex.add_re,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re,
    col_gram_re] at hc
  have Hi : ‖R i j‖^2 ≤ ∑ k, ‖R i k‖^2 :=
    Finset.single_le_sum (f:=fun k=>‖R i k‖^2) (fun k _=>sq_nonneg _) (Finset.mem_univ j)
  have Hj : ‖R i j‖^2 ≤ ∑ k, ‖R k j‖^2 :=
    Finset.single_le_sum (f:=fun k=>‖R k j‖^2) (fun k _=>sq_nonneg _) (Finset.mem_univ i)
  exact ⟨by linarith only [Hi,hr],by linarith only [Hj,hc]⟩
end Astra2.Zz004
end
section
namespace Astra2.Zz004
open Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder
end Astra2.Zz004
end
section
namespace Astra2.Zz001.Geometry
open scoped SimpleGraph BigOperators
end Astra2.Zz001.Geometry
end
section
namespace Astra2.Zz001.Geometry
open scoped SimpleGraph BigOperators
open Finset
end Astra2.Zz001.Geometry
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
structure Zz010 {ι : Type*} (core : ι → Cell) (H : Finset Cell) where
  part : ι → Finset Cell
  graft : ∀ i, GraftedCells {core i} (part i)
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
def pairLower (a b : ℤ) (o : Fin 3) : Vertex :=
  ![(a,b,false),(a,b-1,false),(a-1,b,false)] o
def pairRoot (a b : ℤ) (o : Fin 3) : Fin 4 → Cell :=
  ![![(a,b),(a+1,b+1),(a+1,b),(a,b+1)],
    ![(a,b+1),(a+1,b-1),(a,b),(a+1,b)],
    ![(a+1,b),(a-1,b+1),(a,b),(a,b+1)]] o
def pairPort (a b : ℤ) (o : Fin 3) : Fin 4 → Vertex :=
  ![![(a,b-1,false),(a-1,b,false),(a+1,b,true),(a,b+1,true)],
    ![(a-1,b,false),(a,b,false),(a,b-1,true),(a+1,b-1,true)],
    ![(a,b-1,false),(a,b,false),(a-1,b,true),(a-1,b+1,true)]] o
def pairEnds (i : Fin 4) : Fin 2 → Fin 4 :=
  ![![0,1],![2,3],![0,2],![1,3]] i
def pairCenter (a b : ℤ) (o : Fin 3) (j : Fin 2) : Vertex :=
  ![(a,b,true),pairLower a b o] j
def pairGlobalVertex (a b : ℤ) (o : Fin 3) : Fin 4 ⊕ Fin 2 → Vertex :=
  Sum.elim (pairPort a b o) (pairCenter a b o)
lemma pairRoot_image (a b : ℤ) (o : Fin 3) :
    Finset.univ.image (pairRoot a b o) = cellsOf (a,b,true)∪cellsOf (pairLower a b o) := by
  ext c
  obtain ⟨i,j⟩ := c
  fin_cases o <;>
    simp [pairRoot,pairLower,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
lemma pairRoot_injective (a b : ℤ) (o : Fin 3) : Function.Injective (pairRoot a b o) := by
  intro i j h
  fin_cases o <;> fin_cases i <;> fin_cases j <;> simp_all [pairRoot,Prod.mk.injEq] <;> omega
lemma pairRoot_adj (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    cellGraph.Adj (pairRoot a b o i) (pairRoot a b o j) ↔
      i≠j ∧ ¬(i=0 ∧ j=1) ∧ ¬(i=1 ∧ j=0) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp [pairRoot,grid_neighbors,Prod.mk.injEq] <;> omega
lemma Zz141 (a b : ℤ) (o : Fin 3) :
    Function.Injective (pairGlobalVertex a b o) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j <;> fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp_all [pairGlobalVertex,pairPort,pairCenter,pairLower,Prod.mk.injEq] <;> omega
lemma pairEnds_injective (i : Fin 4) : Function.Injective (pairEnds i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [pairEnds]
lemma pairPort_root_iff (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    pairRoot a b o i∈cellsOf (pairPort a b o j) ↔ j∈Finset.univ.image (pairEnds i) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp [pairRoot,pairPort,pairEnds,cellsOf,Prod.mk.injEq,Fin.exists_fin_succ] <;> omega
lemma pairCenter_root_iff (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) :
    pairRoot a b o i∈cellsOf (pairCenter a b o j) ↔
      (i=0 ∧ j=0) ∨ (i=1 ∧ j=1) ∨ i=2 ∨ i=3 := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp [pairRoot,pairCenter,pairLower,cellsOf,Prod.mk.injEq] <;> omega
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
def pairNext (a b : ℤ) (o : Fin 3) : Fin 4 → Fin 2 → Vertex :=
  ![![![(a,b-1,true), (a-1,b,true)], ![(a+1,b,false), (a,b+1,false)], ![(a+1,b-1,true), (a+1,b-1,false)], ![(a-1,b+1,true), (a-1,b+1,false)]],
    ![![(a-1,b+1,true), (a,b+1,true)], ![(a,b-2,false), (a+1,b-2,false)], ![(a-1,b,true), (a-1,b-1,false)], ![(a+1,b,true), (a+1,b-1,false)]],
    ![![(a+1,b-1,true), (a+1,b,true)], ![(a-2,b,false), (a-2,b+1,false)], ![(a,b-1,true), (a-1,b-1,false)], ![(a,b+1,true), (a-1,b+1,false)]]] o
def pairPortCenterIndex (j : Fin 4) : Fin 2 := ![0,0,1,1] j
lemma pairNext_root_mem (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) :
    pairRoot a b o i∈cellsOf (pairNext a b o i j) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;> simp [pairNext,pairRoot,cellsOf,Prod.mk.injEq] <;> omega
lemma pairNext_injective (a b : ℤ) (o : Fin 3) (i : Fin 4) :
    Function.Injective (pairNext a b o i) := by
  intro j k h
  fin_cases o <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [pairNext,Prod.mk.injEq] <;> omega
lemma pairNext_not_global (a b : ℤ) (o : Fin 3) (i : Fin 4) (j : Fin 2) (k : Fin 4 ⊕ Fin 2) :
    pairNext a b o i j ≠ pairGlobalVertex a b o k := by
  rcases k with k|k <;> fin_cases o <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [pairNext,pairGlobalVertex,pairPort,pairCenter,pairLower,Prod.mk.injEq] <;> omega
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
noncomputable def pairGauge (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) :
    Vertex → Vertex → ℝ := fun u v=>θ u v-g u+g v
lemma pairGauge_antisymm (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) : ∀ u v,pairGauge θ g v u= -pairGauge θ g u v := by
  intro u v
  unfold pairGauge
  rw [hθ]
  ring
lemma pairGauge_phase (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) (u v : Vertex) :
    phaseZ (pairGauge θ g) u v =
      (Complex.exp (Complex.I*(g u:ℂ)))⁻¹ * phaseZ θ u v * Complex.exp (Complex.I*(g v:ℂ)) := by
  unfold pairGauge phaseZ
  push_cast
  rw [show Complex.I*((θ u v:ℂ)-(g u:ℂ)+(g v:ℂ)) =
    -(Complex.I*(g u:ℂ))+Complex.I*(θ u v:ℂ)+Complex.I*(g v:ℂ) by ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_neg]
noncomputable def pairTreePotential (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ) (w : Vertex) : ℝ :=
  if w∈({pairCenter a b o 1,pairPort a b o 2,pairPort a b o 3}:Finset Vertex)
  then -θ (pairCenter a b o 0) (pairCenter a b o 1)-θ (pairCenter a b o 1) w
  else -θ (pairCenter a b o 0) w
noncomputable def pairTreePhase (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ) :=
  pairGauge θ (pairTreePotential a b o θ)
lemma pairTreePotential_centers (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    pairTreePotential a b o θ (pairCenter a b o 0)=0 ∧
    pairTreePotential a b o θ (pairCenter a b o 1)= -θ (pairCenter a b o 0) (pairCenter a b o 1) := by
  have H (j : Fin 2) : θ (pairCenter a b o j) (pairCenter a b o j)=0 := by
    linarith only [hθ (pairCenter a b o j) (pairCenter a b o j)]
  have he (k l : Fin 4 ⊕ Fin 2) (h : k≠l) : pairGlobalVertex a b o k≠pairGlobalVertex a b o l :=
    (Zz141 a b o).ne h
  have hn1 : pairCenter a b o 0≠pairCenter a b o 1 := he (.inr 0) (.inr 1) (by decide)
  have hn2 : pairCenter a b o 0≠pairPort a b o 2 := he (.inr 0) (.inl 2) (by decide)
  have hn3 : pairCenter a b o 0≠pairPort a b o 3 := he (.inr 0) (.inl 3) (by decide)
  simp [pairTreePotential,hn1,hn2,hn3,H]
lemma pairTreePotential_ports (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ) (k : Fin 4) :
    pairTreePotential a b o θ (pairPort a b o k) =
      if k.val<2 then -θ (pairCenter a b o 0) (pairPort a b o k)
      else -θ (pairCenter a b o 0) (pairCenter a b o 1)-θ (pairCenter a b o 1) (pairPort a b o k) := by
  have hc : pairPort a b o k≠pairCenter a b o 1 :=
    (Zz141 a b o).ne (show (Sum.inl k : Fin 4⊕Fin 2)≠Sum.inr 1 by simp)
  have hp (j : Fin 4) : pairPort a b o k=pairPort a b o j ↔ k=j := by
    constructor
    · intro h
      exact Sum.inl.inj ((Zz141 a b o) h)
    · rintro rfl; rfl
  unfold pairTreePotential
  simp only [Finset.mem_insert,Finset.mem_singleton,hc,false_or,hp]
  fin_cases k <;> simp
theorem pairTreePhase_zero (a b : ℤ) (o : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) :
    pairTreePhase a b o θ (pairCenter a b o 0) (pairCenter a b o 1)=0 ∧
    ∀ k : Fin 4, pairTreePhase a b o θ (pairCenter a b o (pairPortCenterIndex k))
      (pairPort a b o k)=0 := by
  obtain ⟨h0,h1⟩ := pairTreePotential_centers a b o θ hθ
  constructor
  · simp [pairTreePhase,pairGauge,h0,h1]
  · intro k
    unfold pairTreePhase pairGauge
    rw [pairTreePotential_ports]
    fin_cases k <;> simp [pairPortCenterIndex,h0,h1] <;> ring
end Astra2.Zz001.Geometry.Zz007
end
section
end
section
namespace Astra2.Zz001
open Matrix
open scoped Matrix ComplexOrder BigOperators
noncomputable def fluxScale {ι : Type*} [DecidableEq ι] (r : ι → ℝ) :
    Matrix ι ι ℂ := Matrix.diagonal (fun i=>(r i:ℂ))
noncomputable def fluxNormalize {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ) :
    Matrix ι ι ℂ := fun i j=>((r i:ℂ)⁻¹)*A i j*((r j:ℂ)⁻¹)
noncomputable def weightedShift {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ)
    (r : ι → ℝ) (t : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i=>((r i^2:ℝ):ℂ))+(Complex.I*(t:ℂ)) • A
lemma Zz080 {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ)
    (hA : A.IsHermitian) : (fluxNormalize A r).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,fluxNormalize,star_mul,star_inv₀,Complex.star_def,Complex.conj_ofReal]
  rw [← Complex.star_def,hA.apply i j]
  ring
lemma Zz081 {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ)
    (color : ι → Bool) (hz : ∀ i j,color i=color j→A i j=0) :
    ∀ i j,color i=color j→fluxNormalize A r i j=0 := by
  intro i j h
  simp [fluxNormalize,hz i j h]
lemma fluxScale_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (hr : ∀ i, r i≠0) :
    fluxScale r*fluxScale (fun i=>(r i)⁻¹)=1 ∧
    fluxScale (fun i=>(r i)⁻¹)*fluxScale r=1 := by
  constructor <;> ext i j <;> by_cases he : i=j <;> simp [fluxScale,Matrix.diagonal_mul,Matrix.one_apply, he,hr i,hr j]
theorem Zz389 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,r i≠0) (t : ℝ) :
    weightedShift A r t=fluxScale r*(1+(Complex.I*(t:ℂ)) • fluxNormalize A r)*fluxScale r := by
  ext i j
  simp only [weightedShift,fluxScale,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.add_apply,Matrix.smul_apply,fluxNormalize,Matrix.one_apply,Matrix.diagonal_apply]
  have hi : (r i:ℂ)≠0 := by exact_mod_cast hr i
  have hj : (r j:ℂ)≠0 := by exact_mod_cast hr j
  have hi' : (r i:ℂ)*(r i:ℂ)⁻¹=1 := mul_inv_cancel₀ hi
  have hj' : (r j:ℂ)*(r j:ℂ)⁻¹=1 := mul_inv_cancel₀ hj
  by_cases h : i=j
  · subst j
    simp only [if_pos rfl]
    push_cast
    calc
      _ = (r i:ℂ)^2+Complex.I*(t:ℂ)*A i i := rfl
      _ = (r i:ℂ)^2+Complex.I*(t:ℂ)*A i i*((r i:ℂ)*(r i:ℂ)⁻¹)^2 := by rw [hi']; ring
      _ = _ := by ring
  · simp only [if_neg h,zero_add]
    calc
      _ = Complex.I*(t:ℂ)*A i j*((r i:ℂ)*(r i:ℂ)⁻¹)*((r j:ℂ)*(r j:ℂ)⁻¹) := by rw [hi',hj'];ring
      _ = _ := by ring
theorem Zz387 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) :
    0<(weightedShift A r t).det := by
  have hp := Zz034 (fluxNormalize A r) color s
    (Zz080 A r hA) (Zz081 A r color hz) t
  have hL : 0<(fluxScale r).det := by
    unfold fluxScale
    rw [Matrix.det_diagonal,←Complex.ofReal_prod]
    exact_mod_cast Finset.prod_pos (fun i _=>hr i)
  rw [Zz389 A r (fun i=>ne_of_gt (hr i)) t,Matrix.det_mul,Matrix.det_mul]
  exact mul_pos (mul_pos hL hp) hL
theorem Zz388 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) :
    (weightedShift A r t)⁻¹=fluxScale (fun i=>(r i)⁻¹)*
      (1+(Complex.I*(t:ℂ)) • fluxNormalize A r)⁻¹*fluxScale (fun i=>(r i)⁻¹) := by
  let L := fluxScale r
  let J := fluxScale (fun i=>(r i)⁻¹)
  let N := (1+(Complex.I*(t:ℂ)) • fluxNormalize A r : Matrix ι ι ℂ)
  have hn : IsUnit N.det := isUnit_iff_ne_zero.mpr (ne_of_gt
    (Zz034 (fluxNormalize A r) color s (Zz080 A r hA)
      (Zz081 A r color hz) t))
  have hd : IsUnit (weightedShift A r t).det := isUnit_iff_ne_zero.mpr (ne_of_gt
    (Zz387 A r hr color s hA hz t))
  have hm : weightedShift A r t=L*N*L :=
    Zz389 A r (fun i=>ne_of_gt (hr i)) t
  have hlj : L*J=1 := (fluxScale_cancel r (fun i=>ne_of_gt (hr i))).1
  have hnn : N*N⁻¹=1 := Matrix.mul_nonsing_inv N hn
  have hright : weightedShift A r t*(J*N⁻¹*J)=1 := by
    rw [hm]
    calc
      _=L*(N*(L*J)*N⁻¹)*J := by noncomm_ring
      _=1 := by rw [hlj,mul_one,hnn,mul_one,hlj]
  calc
    _=(weightedShift A r t)⁻¹*1 := by simp
    _=(weightedShift A r t)⁻¹*(weightedShift A r t*(J*N⁻¹*J)) := by rw [hright]
    _=_ := Matrix.nonsing_inv_mul_cancel_left _ _ hd
end Astra2.Zz001
end
section
namespace Astra2.Zz001
open Matrix
open scoped Matrix ComplexOrder
theorem diagonal_scale_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P.PosSemidef) (hQ : (1-P).PosSemidef)
    (r : ι → ℝ) (hr : ∀ i,1≤r i) :
    (fluxScale (fun i=>(r i)⁻¹)*P*fluxScale (fun i=>(r i)⁻¹)).PosSemidef ∧
    (1-fluxScale (fun i=>(r i)⁻¹)*P*fluxScale (fun i=>(r i)⁻¹)).PosSemidef := by
  let J := fluxScale (fun i=>(r i)⁻¹)
  have hj : Jᴴ=J := by
    ext i j
    by_cases h : i=j
    · subst j; simp [J,fluxScale,Matrix.conjTranspose_apply]
    · simp [J,fluxScale,Matrix.conjTranspose_apply,h,Ne.symm h]
  have h1 := hP.conjTranspose_mul_mul_same J
  rw [hj] at h1
  have h2 := hQ.conjTranspose_mul_mul_same J
  rw [hj] at h2
  have h3 : (1-J*J).PosSemidef := by
    have H : 1-J*J=Matrix.diagonal (fun i=>((1-(r i)⁻¹^2:ℝ):ℂ)) := by
      ext i j
      by_cases h : i=j
      · subst j; simp [J,fluxScale,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.one_apply,pow_two]
      · simp [J,fluxScale,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.one_apply,h]
    rw [H]
    apply Matrix.PosSemidef.diagonal
    intro i
    have hp : 0≤(r i)⁻¹ := inv_nonneg.mpr (by linarith [hr i])
    have hle : (r i)⁻¹≤1 := (inv_le_one₀ (by linarith [hr i])).mpr (hr i)
    change (0:ℂ)≤((1-(r i)⁻¹^2:ℝ):ℂ)
    exact_mod_cast (show 0≤1-(r i)⁻¹^2 by nlinarith only [mul_nonneg hp (sub_nonneg.mpr hle),hle])
  refine ⟨h1,?_⟩
  have he : 1-J*P*J=(1-J*J)+J*(1-P)*J := by noncomm_ring
  rw [he]
  exact h3.add h2
theorem weighted_same_color_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) (he : Function.Injective e) :
    ((weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)).PosSemidef ∧
    (1-(weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)).PosSemidef := by
  classical
  let C := bipartiteBlock color s (fluxNormalize A r)
  let G := (1+t^2 • (Cᴴ*C))⁻¹
  have hG := Zz093 C (t^2) (sq_nonneg t)
  have hP : (G.submatrix e e).PosSemidef := hG.1.submatrix e
  have hQ : (1-G.submatrix e e).PosSemidef := by
    have h := hG.2.submatrix e
    convert h using 1
    ext j k
    simp [Matrix.sub_apply,Matrix.submatrix_apply,Matrix.one_apply,he.eq_iff,G]
  have heq : (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)=
      fluxScale (fun j=>(r (e j).val)⁻¹)*(G.submatrix e e)*fluxScale (fun j=>(r (e j).val)⁻¹) := by
    ext j k
    rw [Zz388 A r (fun i=>by linarith [hr i]) color s hA hz t]
    simp only [Matrix.submatrix_apply,fluxScale,Matrix.diagonal_mul,Matrix.mul_diagonal]
    rw [Zz035 (fluxNormalize A r) color s
      (Zz080 A r hA) (Zz081 A r color hz) t (e j) (e k)]
  rw [heq]
  exact diagonal_scale_contraction _ hP hQ _ (fun j=>hr (e j).val)
theorem Zz401 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) (he : Function.Injective e)
    (z : Fin 2 → ℂ) (hz' : ∀ j,‖z j‖=1) :
    (effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t).PosSemidef ∧
    (dataOf (weightedShift A r t).det.re
      (effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t)).Valid (t^2) := by
  let P := (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)
  have hP := weighted_same_color_contraction A r hr color s hA hz t e he
  have heq : effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t=gramSector P z (t^2) := by
    ext i j
    rw [Zz078]
    rfl
  have hD := Zz387 A r (fun i=>by linarith [hr i]) color s hA hz t
  rw [heq]
  exact ⟨Zz092 _ _ _ (sq_nonneg t) hP.1,
    gramSector_dataValid _ _ _ _ (sq_nonneg t) (RCLike.pos_iff.mp hD).1 hz' hP.1 hP.2⟩
end Astra2.Zz001
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
noncomputable def loadedAdj {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (w : Vertex → Vertex → ℝ) (f : ι → Vertex) : Matrix ι ι ℂ :=
  fun i j=>(w (f i) (f j):ℂ)*physicalAdj H θ f i j
lemma loadedAdj_hermitian {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (f : ι → Vertex) : (loadedAdj H θ w f).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,loadedAdj,star_mul,Complex.star_def,Complex.conj_ofReal,hw]
  rw [←Complex.star_def,(Zz181 H θ hθ f).apply i j]
  ring
lemma loadedAdj_same_color {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (w : Vertex → Vertex → ℝ) (f : ι → Vertex) (i j : ι)
    (hc : (f i).2.2=(f j).2.2) : loadedAdj H θ w f i j=0 := by
  simp [loadedAdj,Zz182 H θ f i j hc]
noncomputable def loadedShift {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) : Matrix ι ι ℂ :=
  weightedShift (loadedAdj H θ w f) (r ∘ f) t
lemma Zz105 {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) :
    loadedShift H θ w r f t =
      WeightedDet.weightedPhaseMatrix (fun i j=>IsEdge H (f i) (f j))
        (fun i j=>if i=j then (r (f i))^2 else t*w (f i) (f j))
        (fun i j=>phaseZ θ (f i) (f j)) := by
  classical
  ext i j
  by_cases h : i=j
  · subst j
    simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,IsEdge,
      Matrix.add_apply,Matrix.smul_apply]
  · by_cases he : IsEdge H (f i) (f j)
    · simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.add_apply,Matrix.smul_apply]
      ring
    · simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.add_apply,Matrix.smul_apply]
theorem Zz106 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ)
    (r : Vertex → ℝ) (o : Vertex) (f : ι → Vertex) (t : ℝ) :
    (loadedShift H (zeroSpokePhase θ o) w r f t).det=(loadedShift H θ w r f t).det := by
  classical
  let d : ι → ℂ := fun i=>phaseZ θ (f i) o
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : loadedShift H (zeroSpokePhase θ o) w r f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*loadedShift H θ w r f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Zz105,Zz105]
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,if_true]
      calc
        _ = ((d i)⁻¹*d i)*((r (f i))^2:ℝ) := by rw [inv_mul_cancel₀ (hd i),one_mul]
        _ = _ := by ring
    · by_cases hr : IsEdge H (f i) (f j)
      · simp [WeightedDet.weightedPhaseMatrix,h,hr,phaseZ_gauge,d]
        ring
      · simp [WeightedDet.weightedPhaseMatrix,h,hr]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show (∏ i,(d i)⁻¹)*(loadedShift H θ w r f t).det*(∏ i,d i)=
      (∏ i,(d i)⁻¹)*(∏ i,d i)*(loadedShift H θ w r f t).det by ring,
    ←Finset.prod_mul_distrib]
  simp [hd]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
noncomputable def portLoadR (a b : Vertex) (α β : ℝ) (u : Vertex) : ℝ := by
  classical
  exact if u=a then Real.sqrt (1+α) else if u=b then Real.sqrt (1+β) else 1
noncomputable def portWeight (a b : Vertex) (w : ℝ) (u v : Vertex) : ℝ := by
  classical
  exact if (u=a ∧ v=b) ∨ (u=b ∧ v=a) then w else 1
noncomputable def portPhase (a b : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    (u v : Vertex) : ℝ := by
  classical
  exact if u=a ∧ v=b then φ else if u=b ∧ v=a then -φ else θ u v
lemma portLoadR_ge_one (a b : Vertex) (α β : ℝ) (ha : 0≤α) (hb : 0≤β) (u : Vertex) :
    1≤portLoadR a b α β u := by
  classical
  unfold portLoadR
  split_ifs
  · have H := Real.sq_sqrt (show 0≤1+α by positivity)
    have h := Real.sqrt_nonneg (1+α)
    nlinarith
  · have H := Real.sq_sqrt (show 0≤1+β by positivity)
    have h := Real.sqrt_nonneg (1+β)
    nlinarith
  · exact le_rfl
lemma portWeight_symm (a b : Vertex) (w : ℝ) (u v : Vertex) :
    portWeight a b w v u=portWeight a b w u v := by
  classical
  by_cases h : (u=a ∧ v=b) ∨ (u=b ∧ v=a)
  · have h' : (v=a ∧ u=b) ∨ (v=b ∧ u=a) := by tauto
    simp [portWeight,h,h']
  · have h' : ¬((v=a ∧ u=b) ∨ (v=b ∧ u=a)) := by tauto
    simp [portWeight,h,h']
lemma portWeight_nonneg (a b : Vertex) (w : ℝ) (hw : 0≤w) (u v : Vertex) :
    0≤portWeight a b w u v := by
  classical
  unfold portWeight
  split
  · exact hw
  · norm_num
lemma portPhase_antisymm (a b : Vertex) (hne : a≠b) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (u v : Vertex) :
    portPhase a b φ θ v u= -portPhase a b φ θ u v := by
  classical
  by_cases hu : u=a
  · subst u
    by_cases hv : v=b
    · subst v; simp [portPhase,hne,hne.symm]
    · simp [portPhase,hne,hv,hθ a v]
  · by_cases hv : u=b
    · subst u
      by_cases h : v=a
      · subst v; simp [portPhase,hne,hne.symm]
      · simp [portPhase,hne.symm,h,hθ b v]
    · simp [portPhase,hu,hv,hθ u v]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
noncomputable def loadedSectorD {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (sectorInterior p i) (sectorInterior p i) ℂ :=
  loadedShift (p.part i) θ w r Subtype.val t
noncomputable def loadedSectorS {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  effectiveSector (nextInInterior p i) (sectorZ p i θ) (loadedSectorD p i θ w r t) t
lemma loadedSectorS_eq {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    loadedSectorS p i θ w r t= -sectorC p i θ t*(loadedSectorD p i θ w r t)⁻¹*sectorB p i θ t := by
  simp [loadedSectorS,effectiveSector,sectorC,sectorB,Matrix.neg_mul]
theorem loadedSectorD_pos {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    0<(loadedSectorD p i θ w r t).det :=
  Zz387 (loadedAdj (p.part i) θ w Subtype.val) _
    (fun u=>by dsimp; linarith [hr u.val]) (fun u : sectorInterior p i=>u.val.2.2) s
    (loadedAdj_hermitian _ θ hθ w hw _) (loadedAdj_same_color _ θ w _) t
theorem loadedSector_valid {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ)
    (hw : ∀ u v,w v u=w u v) (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    (loadedSectorS p i θ w r t).PosSemidef ∧
      (dataOf (loadedSectorD p i θ w r t).det.re (loadedSectorS p i θ w r t)).Valid (t^2) :=
  Zz401 (loadedAdj (p.part i) θ w Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : sectorInterior p i=>u.val.2.2) s
    (loadedAdj_hermitian _ θ hθ w hw _) (loadedAdj_same_color _ θ w _) t
    (nextSameColor p i) (nextSameColor_inj p i) (sectorZ p i θ) (fun j=>phaseZ_norm θ _ _)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
def unloadedAt (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (u : Vertex) : Prop :=
  r u=1 ∧ ∀ v,w u v=1 ∧ w v u=1
theorem loaded_unloaded_row {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) (i j : ι) (h : unloadedAt w r (f i)) :
    loadedShift H θ w r f t i j=physicalShift H θ f t i j := by
  classical
  rw [Zz105,Zz184]
  by_cases e : i=j
  · subst j; simp [WeightedDet.weightedPhaseMatrix,h.1]
  · simp [WeightedDet.weightedPhaseMatrix,e,(h.2 (f j)).1]
theorem loaded_unloaded_col {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) (i j : ι) (h : unloadedAt w r (f j)) :
    loadedShift H θ w r f t i j=physicalShift H θ f t i j := by
  classical
  rw [Zz105,Zz184]
  by_cases e : i=j
  · subst j; simp [WeightedDet.weightedPhaseMatrix,h.1]
  · simp [WeightedDet.weightedPhaseMatrix,e,(h.2 (f i)).2]
theorem loadedGlobal_fromBlocks {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (hg : ∀ v,θ (a,b,s) v=0)
    (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (t : ℝ) :
    loadedShift H θ w r (globalPhysicalEmbedding p) t =
      Matrix.fromBlocks (Matrix.blockDiagonal' (fun i=>loadedSectorD p i θ w r t))
        (globalB p θ t) (globalC p θ t) (centralBlock t) := by
  classical
  have hcore (k : Fin 3 ⊕ Unit) : unloadedAt w r (globalPhysicalEmbedding p (.inr k)) := by
    rcases k with k|k
    · exact htm k
    · exact hc
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,loadedSectorD,
        Zz105,Zz105]
      simp only [WeightedDet.weightedPhaseMatrix,globalPhysicalEmbedding_internal,
        internal_edge_iff_sector p i u]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 3=>loadedSectorD p k θ w r t) u v h,Zz105]
      have he : ¬IsEdge H u.val v.val := sector_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 3,sectorInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [WeightedDet.weightedPhaseMatrix,globalPhysicalEmbedding_internal,he,hh]
  · rw [loaded_unloaded_col H θ w r _ t _ _ (hcore v)]
    rfl
  · rw [loaded_unloaded_row H θ w r _ t _ _ (hcore u)]
    rfl
  · rw [loaded_unloaded_row H θ w r _ t _ _ (hcore u)]
    have he := congrFun (congrFun (globalShift_fromBlocks p θ hθ hg t) (.inr u)) (.inr v)
    exact he
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
theorem loadedGlobalSchur_sum {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v) (t : ℝ) :
    globalC p θ t*(Matrix.blockDiagonal' (fun i=>loadedSectorD p i θ w r t))⁻¹*globalB p θ t =
      -((∑ i : Fin 3,liftSector4 i (loadedSectorS p i θ w r t)) : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℂ) := by
  classical
  have hD (i : Fin 3) : IsUnit (loadedSectorD p i θ w r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedSectorD_pos p i θ hθ w hw r hr t)))
  rw [Zz279 _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [globalC_colBlock p i θ hθ t,globalB_rowBlock p i θ t,extend_sector_mul]
  rw [←liftSector4_neg,loadedSectorS_eq]
  congr 1
  simp [Matrix.neg_mul]
theorem loaded_full_physical_det_factorization {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (hg : ∀ v,θ (a,b,s) v=0)
    (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (r : Vertex → ℝ) (hr : ∀ v,1≤r v)
    (hc : unloadedAt w r (a,b,s)) (htm : ∀ k,unloadedAt w r (terminal a b s k))
    (t : ℝ) :
    (loadedShift H θ w r (Subtype.val : verts H→Vertex) t).det =
      (∏ i : Fin 3,(loadedSectorD p i θ w r t).det)*(gluedCore (t^2) (fun i=>loadedSectorS p i θ w r t)).det := by
  classical
  have hg' : (loadedShift H θ w r (Subtype.val : verts H→Vertex) t).submatrix
      (globalSectorEquiv p) (globalSectorEquiv p)=loadedShift H θ w r (globalPhysicalEmbedding p) t := by
    rw [Zz105,Zz105]
    ext u v
    have hh : (globalSectorEquiv p u).val=globalPhysicalEmbedding p u := rfl
    have hh' : (globalSectorEquiv p v).val=globalPhysicalEmbedding p v := rfl
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,hh,hh', (globalSectorEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (globalSectorEquiv p),hg',
    loadedGlobal_fromBlocks p θ hθ hg w r hc htm t]
  have hD (i : Fin 3) : IsUnit (loadedSectorD p i θ w r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (loadedSectorD_pos p i θ hθ w hw r hr t)))
  rw [det_sector_schur _ _ _ _ (Zz037 _ hD),
    Zz069,loadedGlobalSchur_sum p θ hθ w hw r hr t,sub_neg_eq_add,centralBlock_det_eliminate]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.WeightedDet
open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder
lemma zero_term_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) (σ : Perm ι) :
    signedTerm (weightedPhaseMatrix R amp (fun _ _=>1)) σ =
      ((by classical exact if ∀ i, σ i≠i→R (σ i) i then ∏ i, amp (σ i) i else 0 : ℝ):ℂ) := by
  classical
  let N := weightedPhaseMatrix R amp (fun _ _=>1)
  let w (σ : Perm ι) : ℝ := if ∀ i, σ i≠i→R (σ i) i then ∏ i, amp (σ i) i else 0
  have hzero (σ : Perm ι) : signedTerm N σ = (w σ:ℂ) := by
    by_cases H : ∀ i, σ i≠i→R (σ i) i
    · have hprod : (∏ i, N (σ i) i) =
          Complex.I^σ.support.card * ∏ i, (amp (σ i) i:ℂ) := by
        have hI : (∏ i : ι, if σ i=i then (1:ℂ) else Complex.I) =
            Complex.I^σ.support.card := by
          calc
            _ = ∏ i ∈ σ.support, (if σ i=i then (1:ℂ) else Complex.I) := by
              symm
              apply Finset.prod_subset (Finset.subset_univ _)
              intro i _ hi
              have he : σ i=i := by simpa [Equiv.Perm.mem_support] using hi
              simp [he]
            _ = _ := by
              rw [← Finset.prod_const]
              apply Finset.prod_congr rfl
              intro i hi
              have he : σ i≠i := Equiv.Perm.mem_support.mp hi
              simp [he]
        calc
          _ = ∏ i : ι, (if σ i=i then (1:ℂ) else Complex.I) * (amp (σ i) i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i hi
            by_cases h : σ i=i
            · simp [N,weightedPhaseMatrix,h]
            · simp [N,weightedPhaseMatrix,h,H i h]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I σ (hcyc σ H),one_mul]
      rw [show w σ = ∏ i, amp (σ i) i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→R (σ i) i := fun e => hr (e i hi)
      have e : N (σ i) i=0 := by simp [N,weightedPhaseMatrix,hi,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  exact hzero σ
theorem weighted_zero_det_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp amp' : ι → ι → ℝ)
    (ha : ∀ i j,0≤amp i j) (hle : ∀ i j,amp i j≤amp' i j)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) :
    (weightedPhaseMatrix R amp (fun _ _=>1)).det ≤
      (weightedPhaseMatrix R amp' (fun _ _=>1)).det := by
  classical
  rw [Matrix.det_apply',Matrix.det_apply']
  change ∑ σ,signedTerm (weightedPhaseMatrix R amp (fun _ _=>1)) σ ≤
    ∑ σ,signedTerm (weightedPhaseMatrix R amp' (fun _ _=>1)) σ
  simp_rw [zero_term_weight R _ hcyc,←Complex.ofReal_sum]
  exact_mod_cast (Finset.sum_le_sum (fun σ (_ : σ∈(Finset.univ : Finset (Perm ι)))=> by
    split_ifs with h
    · exact Finset.prod_le_prod (fun i _=>ha _ _) (fun i _=>hle _ _)
    · exact le_rfl))
end Astra2.Zz001.WeightedDet
end
section
namespace Astra2.Zz001.WeightedDet
open Matrix Complex Finset Equiv
open scoped BigOperators ComplexOrder
lemma weighted_zero_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ)
    (ha : ∀ i j,0≤amp i j)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) :
    0≤(weightedPhaseMatrix R amp (fun _ _=>1)).det := by
  classical
  rw [Matrix.det_apply']
  change 0≤∑ σ,signedTerm (weightedPhaseMatrix R amp (fun _ _=>1)) σ
  simp_rw [zero_term_weight R amp hcyc,←Complex.ofReal_sum]
  exact_mod_cast (Finset.sum_nonneg (fun σ (_ : σ∈(Finset.univ : Finset (Perm ι)))=> by
    split_ifs with h
    · exact Finset.prod_nonneg (fun i _=>ha _ _)
    · exact le_rfl))
theorem Zz403 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp amp' : ι → ι → ℝ)
    (ha : ∀ i j,0≤amp i j) (hle : ∀ i j,amp i j≤amp' i j)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) :
    ‖(weightedPhaseMatrix R amp (fun _ _=>1)).det‖ ≤
      ‖(weightedPhaseMatrix R amp' (fun _ _=>1)).det‖ := by
  have ha' (i j : ι) := (ha i j).trans (hle i j)
  rw [Zz057 _ (weighted_zero_nonneg R amp ha hcyc),
    Zz057 _ (weighted_zero_nonneg R amp' ha' hcyc)]
  exact (RCLike.le_iff_re_im.mp (weighted_zero_det_monotone R amp amp' ha hle hcyc)).1
end Astra2.Zz001.WeightedDet
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.Zz004 (cross_phase_exists phase)
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz002
open Astra2.Zz001 Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder
end Astra2.Zz002
end
section
namespace Astra2.Zz002
open Astra2.Zz004 Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder
theorem same_color_phase_min_forces_negative_real (z : ℂ) (x : ℝ) (hx : 0<x)
    (hmin : ∀ φ : ℝ, ‖z+(x:ℂ)*phase 0‖^2 ≤ ‖z+(x:ℂ)*phase φ‖^2) :
    z=-(‖z‖:ℂ) := by
  obtain ⟨ψ,hψ⟩ := same_phase_exists z
  have hnphase : ‖phase ψ‖=1 := by simp [phase,Complex.norm_exp,Complex.mul_re]
  have hnorm : ‖z+(x:ℂ)*phase ψ‖^2=(x-‖z‖)^2 := by
    calc
      _=‖-(‖z‖:ℂ)*phase ψ+(x:ℂ)*phase ψ‖^2 :=
        congrArg (fun w : ℂ=>‖w+(x:ℂ)*phase ψ‖^2) hψ
      _=‖((x-‖z‖:ℝ):ℂ)*phase ψ‖^2 := by congr 1;congr 1;push_cast;ring
      _= _ := by rw [norm_mul,hnphase,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hzsum : ‖z+(x:ℂ)‖^2=(z.re+x)^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [Complex.add_re,Complex.add_im]
    ring
  have hzsq : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have H := hmin ψ
  rw [phase_zero,mul_one,hzsum,hnorm] at H
  have hre : z.re≤ -‖z‖ := by
    by_contra hn
    have Hpos := mul_pos hx (show 0<z.re+‖z‖ by linarith only [lt_of_not_ge hn])
    nlinarith only [H,hzsq,Hpos]
  have hre' : -‖z‖≤z.re := by
    have h := Complex.abs_re_le_norm z
    exact (abs_le.mp h).1
  have he : z.re= -‖z‖ := le_antisymm hre hre'
  have him : z.im=0 := by
    rw [he] at hzsq
    have H : z.im*z.im=0 := by nlinarith only [hzsq]
    exact (mul_eq_zero.mp H).elim id id
  apply Complex.ext <;> simp [he,him]
theorem Zz383 (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hherm : star (S 1 0)=S 0 1)
    (hbound : ‖S 0 1‖^2≤(S 0 0).re*(S 1 1).re) :
    ∃ a b d φ : ℝ,0≤a ∧ 0≤b ∧ 0≤d ∧
      S 0 0=((a^2:ℝ):ℂ) ∧ S 1 1=((b^2+d:ℝ):ℂ) ∧
      S 0 1=((a*b:ℝ):ℂ)*phase φ ∧ S 1 0=star (((a*b:ℝ):ℂ)*phase φ) := by
  let α := (S 0 0).re
  let β := (S 1 1).re
  have ha : 0≤α := (RCLike.nonneg_iff.mp (hdiag 0)).1
  have hb : 0≤β := (RCLike.nonneg_iff.mp (hdiag 1)).1
  have h00 : S 0 0=(α:ℂ) := Zz191 _ (hdiag 0)
  have h11 : S 1 1=(β:ℂ) := Zz191 _ (hdiag 1)
  have h10 : S 1 0=star (S 0 1) := by rw [←hherm,star_star]
  by_cases hα : α=0
  · have H : ‖S 0 1‖^2≤0 := by simpa [α,β,hα] using hbound
    have hn : ‖S 0 1‖=0 := by nlinarith only [H,norm_nonneg (S 0 1)]
    have hz := norm_eq_zero.mp hn
    refine ⟨0,0,β,0,le_rfl,le_rfl,hb,?_,?_,?_,?_⟩
    · rw [h00,hα];norm_num
    · rw [h11];norm_num
    · rw [hz];norm_num
    · rw [h10,hz];norm_num
  let a := Real.sqrt α
  have hapos : 0<a := Real.sqrt_pos.mpr (lt_of_le_of_ne ha (Ne.symm hα))
  have hasq : a^2=α := Real.sq_sqrt ha
  let b := ‖S 0 1‖/a
  have hbn : 0≤b := div_nonneg (norm_nonneg _) hapos.le
  have hab : a*b=‖S 0 1‖ := by unfold b;field_simp [ne_of_gt hapos]
  have hbsq : b^2≤β := by
    unfold b
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos hapos 2)).2
    rw [hasq,mul_comm]
    exact hbound
  obtain ⟨φ,hφ⟩ := same_phase_exists (-(S 0 1))
  have he : S 0 1=(‖S 0 1‖:ℂ)*phase φ := by
    simp only [norm_neg] at hφ
    linear_combination -hφ
  refine ⟨a,b,β-b^2,φ,hapos.le,hbn,sub_nonneg.mpr hbsq,?_,?_,?_,?_⟩
  · rw [h00,hasq]
  · rw [h11,show b^2+(β-b^2)=β by ring]
  · rw [hab];exact he
  · rw [hab,←he,h10]
end Astra2.Zz002
end
section
namespace Astra2.Zz001.Geometry.Zz007
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz001.Geometry.Zz007.SharedCase
open Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
noncomputable def sectorBodyVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    ((sectorInterior p i ⊕ Fin 2) ⊕ Unit) → verts (p.part i)
  | .inl u=>⟨(localSectorVertex p i u).val,
      (Finset.mem_erase.mp (localSectorVertex p i u).property).2⟩
  | .inr _=>⟨(a,b,s),actual_center_in_sector p i⟩
lemma sectorBodyVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Bijective (sectorBodyVertex p i) := by
  constructor
  · intro j k h
    rcases j with j|j <;> rcases k with k|k
    · have he := congrArg (fun z : verts (p.part i)=>z.val) h
      exact congrArg Sum.inl ((localSectorVertex_bijective p i).1 (Subtype.ext he))
    · exact False.elim ((Finset.mem_erase.mp (localSectorVertex p i j).property).1
        (congrArg Subtype.val h))
    · exact False.elim ((Finset.mem_erase.mp (localSectorVertex p i k).property).1
        ((congrArg Subtype.val h).symm))
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · intro v
    by_cases h : v.val=(a,b,s)
    · exact ⟨.inr (),Subtype.ext h.symm⟩
    · obtain ⟨j,hj⟩ := (localSectorVertex_bijective p i).2
          ⟨v.val,Finset.mem_erase.mpr ⟨h,v.property⟩⟩
      have he := congrArg (fun z : sectorWithoutCenter p i=>z.val) hj
      exact ⟨.inl j,Subtype.ext he⟩
noncomputable def sectorBodyEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    ((sectorInterior p i ⊕ Fin 2) ⊕ Unit) ≃ verts (p.part i) :=
  Equiv.ofBijective _ (sectorBodyVertex_bijective p i)
lemma Zz281 {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (z : sectorInterior p i) :
    (sectorBodyEquiv p i (.inl (.inl z))).val=z.val := rfl
lemma Zz282 {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    (sectorBodyEquiv p i (.inl (.inr j))).val=terminal a b s (sectorEnds i j) := rfl
lemma Zz280 {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (u : Unit) :
    (sectorBodyEquiv p i (.inr u)).val=(a,b,s) := rfl
end Astra2.Zz001.Geometry.Zz007.SharedCase
namespace Astra2.Zz001.Geometry.Zz007
open Matrix
open scoped Matrix ComplexOrder
noncomputable def centerSpokeWeight (c u v : Vertex) (a b t : ℝ) (x y : Vertex) : ℝ :=
  portWeight c u (a/t) x y*portWeight c v (b/t) x y
noncomputable def centerSpokePhase (c u v : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ) :
    Vertex → Vertex → ℝ :=
  portPhase c v φ (portPhase c u 0 θ)
lemma Zz046 (c u v : Vertex) (a b t : ℝ) (x y : Vertex) :
    centerSpokeWeight c u v a b t y x=centerSpokeWeight c u v a b t x y := by
  unfold centerSpokeWeight
  rw [portWeight_symm c u (a/t) x y,portWeight_symm c v (b/t) x y]
lemma Zz045 (c u v : Vertex) (a b t : ℝ)
    (ha : 0≤a) (hb : 0≤b) (ht : 0<t) (x y : Vertex) :
    0≤centerSpokeWeight c u v a b t x y :=
  mul_nonneg (portWeight_nonneg _ _ _ (div_nonneg ha ht.le) _ _)
    (portWeight_nonneg _ _ _ (div_nonneg hb ht.le) _ _)
lemma Zz043 (c u v : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    (hcu : c≠u) (hcv : c≠v) (hθ : ∀ x y,θ y x= -θ x y) :
    ∀ x y,centerSpokePhase c u v φ θ y x= -centerSpokePhase c u v φ θ x y :=
  portPhase_antisymm c v hcv φ _ (portPhase_antisymm c u hcu 0 θ hθ)
lemma centerSpoke_unloaded (c u v : Vertex) (a b t d : ℝ) (z : Vertex)
    (hz : z≠c) (hu : z≠u) (hv : z≠v) :
    unloadedAt (centerSpokeWeight c u v a b t) (portLoadR u v 0 d) z := by
  refine ⟨by simp [portLoadR,hu,hv],?_⟩
  intro w
  constructor <;> simp [centerSpokeWeight,portWeight,hz,hu,hv]
lemma Zz048 (c u v : Vertex) (a b t : ℝ) (x y : Vertex)
    (hx : x≠c) (hy : y≠c) : centerSpokeWeight c u v a b t x y=1 := by
  simp [centerSpokeWeight,portWeight,hx,hy]
lemma Zz047 (c u v : Vertex) (φ : ℝ) (θ : Vertex → Vertex → ℝ)
    (x y : Vertex) (hx : x≠c) (hy : y≠c) : centerSpokePhase c u v φ θ x y=θ x y := by
  simp [centerSpokePhase,portPhase,hx,hy]
end Astra2.Zz001.Geometry.Zz007
namespace Astra2.Zz002
open Astra2.Zz004 Matrix
open scoped Matrix ComplexOrder
noncomputable def spokeCol (a b φ : ℝ) : Matrix (Fin 2) Unit ℂ :=
  fun i _=>if i=0 then Complex.I*(a:ℂ) else Complex.I*(b:ℂ)*phase (-φ)
noncomputable def spokeRow (a b φ : ℝ) : Matrix Unit (Fin 2) ℂ :=
  fun _ i=>if i=0 then Complex.I*(a:ℂ) else Complex.I*(b:ℂ)*phase φ
noncomputable def spokePortD (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1:ℂ),(1+d:ℂ)]
noncomputable def spokeCorrection (a b d φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((a^2:ℝ):ℂ),((a*b:ℝ):ℂ)*phase φ;
    star (((a*b:ℝ):ℂ)*phase φ),((b^2+d:ℝ):ℂ)]
lemma Zz333 (a b d φ : ℝ) :
    spokePortD d-spokeCol a b φ*spokeRow a b φ=1+spokeCorrection a b d φ := by
  have hp : phase (-φ)*phase φ=1 := by
    rw [phase,phase,←Complex.exp_add]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spokePortD,spokeCol,spokeRow,spokeCorrection,Matrix.diagonal_apply,
      Matrix.mul_apply,Fintype.sum_unique,Matrix.one_apply,phase_star,star_mul,
      Complex.star_def,Complex.conj_ofReal,←Complex.star_def]
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    calc
      _=1+(d:ℂ)-Complex.I^2*(b:ℂ)^2*(phase (-φ)*phase φ) := by ring
      _=_ := by rw [hp,Complex.I_sq];ring
theorem two_spoke_body_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ)
    [Invertible D] (a b d φ : ℝ) :
    (Matrix.fromBlocks (Matrix.fromBlocks D B C (spokePortD d))
      (Matrix.fromRows (0:Matrix ι Unit ℂ) (spokeCol a b φ))
      (Matrix.fromCols (0:Matrix Unit ι ℂ) (spokeRow a b φ))
      (1:Matrix Unit Unit ℂ)).det =
      D.det*(1+(-C*D⁻¹*B)+spokeCorrection a b d φ).det := by
  rw [Matrix.det_fromBlocks_one₂₂]
  have he :
      Matrix.fromBlocks D B C (spokePortD d)-
        Matrix.fromRows (0:Matrix ι Unit ℂ) (spokeCol a b φ)*
        Matrix.fromCols (0:Matrix Unit ι ℂ) (spokeRow a b φ)=
      Matrix.fromBlocks D B C (spokePortD d-spokeCol a b φ*spokeRow a b φ) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp only [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique,
        Matrix.fromRows_apply_inl,Matrix.fromRows_apply_inr,Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,zero_mul,mul_zero,sub_zero]
  rw [he,Zz333,Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]
  congr 1
  apply congrArg Matrix.det
  simp only [Matrix.neg_mul,sub_eq_add_neg]
  abel
end Astra2.Zz002
namespace Astra2.Zz002
open Astra2.Zz004 Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder
noncomputable def sameColorStar (x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1+x:ℝ):ℂ),(x:ℂ)*phase φ;(x:ℂ)*phase (-φ),((1+x:ℝ):ℂ)]
lemma sameColorStar_diag (x φ : ℝ) (i : Fin 2) : sameColorStar x φ i i=((1+x:ℝ):ℂ) := by
  fin_cases i <;> rfl
lemma sameColorStar_herm (x φ : ℝ) : star (sameColorStar x φ 1 0)=sameColorStar x φ 0 1 := by
  change star ((x:ℂ)*phase (-φ))=(x:ℂ)*phase φ
  simp [star_mul,phase_star,neg_neg,Complex.star_def,mul_comm]
theorem Zz275 (x φ : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : ∀ i,0≤S i i) (hs : star (S 1 0)=S 0 1) :
    (sameColorStar x φ+S).det =
      (((1+x+(S 0 0).re)*(1+x+(S 1 1).re)-‖S 0 1+(x:ℂ)*phase φ‖^2:ℝ):ℂ) := by
  have H10 : (sameColorStar x φ+S) 1 0=star ((sameColorStar x φ+S) 0 1) := by
    have H : star ((sameColorStar x φ+S) 1 0)=(sameColorStar x φ+S) 0 1 := by
      simp only [Matrix.add_apply,star_add,sameColorStar_herm,hs]
    rw [←H,star_star]
  rw [Matrix.det_fin_two,H10,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h00 : (sameColorStar x φ+S) 0 0=(((1+x+(S 0 0).re:ℝ)):ℂ) := by
    rw [Matrix.add_apply,sameColorStar_diag]
    nth_rw 1 [Zz191 _ (hd 0)]
    push_cast
    ring
  have h11 : (sameColorStar x φ+S) 1 1=(((1+x+(S 1 1).re:ℝ)):ℂ) := by
    rw [Matrix.add_apply,sameColorStar_diag]
    nth_rw 1 [Zz191 _ (hd 1)]
    push_cast
    ring
  have h01 : (sameColorStar x φ+S) 0 1=S 0 1+(x:ℂ)*phase φ := by
    change (x:ℂ)*phase φ+S 0 1=S 0 1+(x:ℂ)*phase φ
    ring
  rw [h00,h11,h01]
  push_cast
  ring
theorem sameColorStar_phase_max_forces_sign (D : ℂ) (hD : 0<D)
    (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : ∀ i,0≤S i i) (hs : star (S 1 0)=S 0 1)
    (x : ℝ) (hx : 0<x)
    (hpos : ∀ φ,0≤D*(sameColorStar x φ+S).det)
    (hmax : ∀ φ,‖D*(sameColorStar x φ+S).det‖≤‖D*(sameColorStar x 0+S).det‖) :
    S 0 1=-(‖S 0 1‖:ℂ) := by
  have hDre : 0<D.re := (RCLike.pos_iff.mp hD).1
  apply same_color_phase_min_forces_negative_real _ x hx
  intro φ
  have H := hmax φ
  rw [Zz057 _ (hpos φ),Zz057 _ (hpos 0),
    Zz275 x φ S hd hs,Zz275 x 0 S hd hs] at H
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at H
  have H' := le_of_mul_le_mul_left H hDre
  linarith only [H']
end Astra2.Zz002
namespace Astra2.Zz002
open Astra2.Zz004 Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder
noncomputable def alignedSamePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,(‖T 0 1‖:ℂ);(‖T 0 1‖:ℂ),T 1 1]
theorem Zz023 (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : T.IsHermitian) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ alignedSamePort T=Q*T*Qᴴ ∧
      (∀ d S,dataOf d (Qᴴ*S*Q)=dataOf d S) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        (1+S+alignedSamePort T).det=(1+Qᴴ*S*Q+T).det := by
  obtain ⟨ψ,hψ⟩ := same_phase_exists (-(T 0 1))
  have hz : T 0 1=(‖T 0 1‖:ℂ)*phase ψ := by
    simp only [norm_neg] at hψ
    linear_combination -hψ
  let q := phase ψ
  have hn : ‖q‖=1 := by simp [q,phase,Complex.norm_exp,Complex.mul_re]
  have hq : q*star q=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    norm_num
  have hq' : star q*q=1 := by rw [mul_comm,hq]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,q]
  have hQ : Qᴴ=Matrix.diagonal ![1,star q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  have h₁ : Qᴴ*Q=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq']
    change star q*q=1
    exact hq'
  have h₂ : Q*Qᴴ=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq]
    change q*star q=1
    exact hq
  have hT10 : T 1 0=star (T 0 1) := (hT.apply 1 0).symm
  have hTalign : alignedSamePort T=Q*T*Qᴴ := by
    rw [hQ]
    unfold Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignedSamePort,Matrix.mul_diagonal,Matrix.diagonal_mul,hq,hq']
    · calc
        _=(‖T 0 1‖:ℂ)*(q*star q) := by rw [hq,mul_one]
        _=T 0 1*star q := by rw [←mul_assoc]; exact congrArg (fun z : ℂ=>z*star q) hz.symm
    · have h : q*T 1 0=(‖T 0 1‖:ℂ) := by
        calc
          _=q*star (T 0 1) := by rw [hT10]
          _=q*star ((‖T 0 1‖:ℂ)*q) := congrArg (fun z : ℂ=>q*star z) hz
          _=(‖T 0 1‖:ℂ)*(q*star q) := by
            rw [star_mul]
            have H : star ((‖T 0 1‖:ℝ):ℂ)=(‖T 0 1‖:ℂ) := by simp [Complex.star_def]
            rw [H]
            ring
          _=_ := by rw [hq,mul_one]
      exact h.symm
    · calc
        _=(q*star q)*T 1 1 := by rw [hq,one_mul]
        _=q*T 1 1*star q := by ring
  refine ⟨Q,h₁,h₂,hTalign,?_,?_⟩
  · intro d S
    have Hdiag (i : Fin 2) : (Qᴴ*S*Q) i i=S i i := by
      rw [hQ]
      unfold Q
      fin_cases i <;> simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hq']
      change star q*S 1 1*q=S 1 1
      rw [show star q*S 1 1*q=(star q*q)*S 1 1 by ring,hq',one_mul]
    have Hnorm : ‖(Qᴴ*S*Q) 0 1‖=‖S 0 1‖ := by
      rw [hQ]
      unfold Q
      simp [Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,hn]
    unfold dataOf
    rw [Hdiag,Hdiag,Hnorm]
  · intro S
    have heq : Qᴴ*(1+S+alignedSamePort T)*Q=1+Qᴴ*S*Q+T := by
      rw [hTalign]
      simp only [mul_add,add_mul,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Qᴴ Q,h₁,Matrix.one_mul,
        ←Matrix.mul_assoc T Qᴴ,Matrix.mul_assoc Q T,Matrix.one_mul]
    calc
      _=(Qᴴ*(1+S+alignedSamePort T)*Q).det := by
        rw [Matrix.det_mul,Matrix.det_mul,
          show Qᴴ.det*(1+S+alignedSamePort T).det*Q.det=Qᴴ.det*Q.det*(1+S+alignedSamePort T).det by ring,
          ←Matrix.det_mul,h₁,Matrix.det_one,one_mul]
      _=_ := by rw [heq]
end Astra2.Zz002
namespace Astra2.Zz002
open Astra2.Zz001 Astra2.Zz001.Geometry.Zz007 Matrix
open scoped Matrix ComplexOrder BigOperators
lemma Zz336 (i : Fin 3) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S.PosSemidef) : (terminalBlockLift i S).PosSemidef := by
  let F : Matrix (Fin 2) (Fin 3) ℂ := fun j k=>if k=sectorEnds i j then 1 else 0
  have he : terminalBlockLift i S=Fᴴ*S*F := by
    ext j k
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [F,terminalBlockLift,sectorEnds]
  rw [he]
  exact hS.conjTranspose_mul_mul_same F
theorem Zz083 (x : ℝ) (hx : 0≤x)
    (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (hS : ∀ i,(S i).PosSemidef) :
    (gluedCore x S-1).PosSemidef := by
  let J : Matrix (Fin 1) (Fin 3) ℂ := fun _ _=>1
  let X : Matrix (Fin 3) (Fin 3) ℂ := fun _ _=>(x:ℂ)
  have hX : X.PosSemidef := by
    have H : (Matrix.diagonal (fun _ : Fin 1=>(x:ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun _=>show 0≤(x:ℂ) by exact_mod_cast hx)
    have he : X=Jᴴ*Matrix.diagonal (fun _ : Fin 1=>(x:ℂ))*J := by
      ext i j
      simp only [Matrix.mul_apply,Fin.sum_univ_one,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
      simp [J,X]
    rw [he]
    exact H.conjTranspose_mul_mul_same J
  have he : gluedCore x S-1=X+((terminalBlockLift 0 (S 0)+terminalBlockLift 1 (S 1))+terminalBlockLift 2 (S 2)) := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.one_apply]
    simp [gluedCore,X,Fin.sum_univ_three]
    ring
  rw [he]
  exact hX.add (((Zz336 0 _ (hS 0)).add (Zz336 1 _ (hS 1))).add
    (Zz336 2 _ (hS 2)))
def corePortIndex (i : Fin 3) : Fin 2 ⊕ Fin 1 → Fin 3 :=
  fun j=>match j with | .inl k=>sectorEnds i k | .inr _=>i
lemma corePortIndex_bijective (i : Fin 3) : Function.Bijective (corePortIndex i) := by
  constructor
  · intro j k h
    rcases j with j|j <;> rcases k with k|k
    · exact congrArg Sum.inl (sectorEnds_injective i h)
    · exact False.elim (sectorEnds_ne i j h.symm)
    · exact False.elim (sectorEnds_ne i k h)
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · intro j
    by_cases h : j=i
    · exact ⟨.inr 0,h.symm⟩
    · obtain ⟨k,hk⟩ := sectorEnds_cover i j (Ne.symm h)
      exact ⟨.inl k,hk⟩
noncomputable def corePortEquiv (i : Fin 3) : (Fin 2 ⊕ Fin 1) ≃ Fin 3 :=
  Equiv.ofBijective _ (corePortIndex_bijective i)
def outsideA (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  O.submatrix (sectorEnds i) (sectorEnds i)
def outsideB (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : Matrix (Fin 2) (Fin 1) ℂ :=
  O.submatrix (sectorEnds i) (fun _=>i)
def outsideD (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : Matrix (Fin 1) (Fin 1) ℂ :=
  O.submatrix (fun _=>i) (fun _=>i)
noncomputable def outsideT (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  outsideA O i-1-outsideB O i*(outsideD O i)⁻¹*(outsideB O i)ᴴ
theorem outsideT_psd (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3)
    (hO : O.IsHermitian) (hK : (O-1).PosSemidef) : (outsideT O i).PosSemidef := by
  classical
  have hd : 0<O i i := by
    have h := hK.diag_nonneg (i:=i)
    change 0≤(O-1) i i at h
    simp only [Matrix.sub_apply,Matrix.one_apply,if_pos rfl] at h
    exact zero_lt_one.trans_le (sub_nonneg.mp h)
  let A := outsideA O i
  let B := outsideB O i
  let D := outsideD O i
  have Ddiag : D=Matrix.diagonal (fun _ : Fin 1=>O i i) := by ext j k;fin_cases j <;> fin_cases k <;> rfl
  have hDp : D.PosDef := by rw [Ddiag,Matrix.posDef_diagonal_iff];intro j;exact hd
  letI : Invertible D := Matrix.invertibleOfIsUnitDet _
    ((Matrix.isUnit_iff_isUnit_det _).mp hDp.isUnit)
  let E : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun k=>if k=i then 1 else 0)
  have hE : E.PosSemidef := Matrix.PosSemidef.diagonal (fun k=>by by_cases h : k=i <;> simp [h])
  have H := (hK.add hE).submatrix (corePortEquiv i)
  have he : (O-1+E).submatrix (corePortEquiv i) (corePortEquiv i)=Matrix.fromBlocks (A-1) B Bᴴ D := by
    ext j k
    rcases j with j|j <;> rcases k with k|k
    · simp [corePortEquiv,corePortIndex,A,outsideA,E,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,
        Matrix.one_apply,(sectorEnds_injective i).eq_iff,(sectorEnds_ne i j).symm]
      rw [Matrix.diagonal_apply]
      by_cases h : sectorEnds i j=sectorEnds i k <;> simp [h,(sectorEnds_ne i j).symm,(sectorEnds_ne i k).symm]
    · simp [corePortEquiv,corePortIndex,B,outsideB,E,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,
        Matrix.one_apply,(sectorEnds_ne i j).symm]
    · simp [corePortEquiv,corePortIndex,B,outsideB,E,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,
        Matrix.one_apply,sectorEnds_ne i k,hO.apply]
    · simp [corePortEquiv,corePortIndex,D,outsideD,E,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,
        Matrix.one_apply]
  rw [he] at H
  exact (Matrix.PosDef.fromBlocks₂₂ (A-1) B hDp).mp H
theorem outsideT_factor (O : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3)
    (hO : O.IsHermitian) (hd : 0<O i i) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    (O+terminalBlockLift i S).det=O i i*(1+S+outsideT O i).det := by
  classical
  let A := outsideA O i
  let B := outsideB O i
  let D := outsideD O i
  have hdetD : D.det=O i i := by rw [Matrix.det_fin_one];rfl
  letI : Invertible D := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr (by rw [hdetD];exact ne_of_gt hd))
  have ee : ∀ k,(corePortEquiv i) k=corePortIndex i k := fun k=>rfl
  have he : (O+terminalBlockLift i S).submatrix (corePortEquiv i) (corePortEquiv i)=Matrix.fromBlocks (A+S) B Bᴴ D := by
    ext j k
    rcases j with j|j <;> rcases k with k|k
    · change O (sectorEnds i j) (sectorEnds i k)+terminalBlockLift i S (sectorEnds i j) (sectorEnds i k)=
          O (sectorEnds i j) (sectorEnds i k)+S j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [terminalBlockLift,sectorEnds]
    · change O (sectorEnds i j) i+terminalBlockLift i S (sectorEnds i j) i=O (sectorEnds i j) i
      fin_cases i <;> fin_cases j <;> simp [terminalBlockLift,sectorEnds]
    · change O i (sectorEnds i k)+terminalBlockLift i S i (sectorEnds i k)=star (O (sectorEnds i k) i)
      rw [hO.apply i (sectorEnds i k)]
      fin_cases i <;> fin_cases k <;> simp [terminalBlockLift,sectorEnds]
    · change O i i+terminalBlockLift i S i i=O i i
      fin_cases i <;> simp [terminalBlockLift]
  rw [←Matrix.det_submatrix_equiv_self (corePortEquiv i),he,Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,hdetD]
  congr 1
  apply congrArg Matrix.det
  change A+S-B*D⁻¹*Bᴴ=1+S+(A-1-B*D⁻¹*Bᴴ)
  abel
end Astra2.Zz002
end
section
namespace Astra2.Zz001.Geometry.Zz007.SharedCase
open Astra2.Zz001.Geometry.Zz007
open Astra2.Zz002 Astra2.Zz004 Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
end Astra2.Zz001.Geometry.Zz007.SharedCase
namespace Astra2.Zz002
open Astra2.Zz001 Matrix
open scoped Matrix ComplexOrder BigOperators
lemma terminalBlockLift_zero (i : Fin 3) : terminalBlockLift i 0=0 := by
  ext j k
  simp [terminalBlockLift]
lemma gluedCore_update (x : ℝ) (S : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin 3) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    gluedCore x (Function.update S i T)=
      gluedCore x (Function.update S i 0)+terminalBlockLift i T := by
  ext j k
  fin_cases i <;>
    simp [gluedCore,Matrix.add_apply,Fin.sum_univ_three,Function.update,terminalBlockLift_zero] <;> ring
end Astra2.Zz002
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph
theorem lace_shared_card_two {u v : Vertex} (h : lace u v) :
    (cellsOf u∩cellsOf v).card=2 := by
  obtain ⟨a,b,t⟩ := u
  cases t
  · rcases (lace_down a b v).mp h with rfl|rfl|rfl
    · have he : cellsOf (a,b,false)∩cellsOf (a,b,true)={(a+1,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,false)∩cellsOf (a,b+1,true)={(a,b+1),(a+1,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,false)∩cellsOf (a+1,b,true)={(a+1,b),(a+1,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
  · rcases (lace_up a b v).mp h with rfl|rfl|rfl
    · have he : cellsOf (a,b,true)∩cellsOf (a,b,false)={(a+1,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,true)∩cellsOf (a,b-1,false)={(a,b),(a+1,b)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,true)∩cellsOf (a-1,b,false)={(a,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder SimpleGraph BigOperators
open Matrix Equiv
lemma cata_cycleType_embedding (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v∈verts H,(cellsOf v∩H).card≤2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι ↪ Vertex)
    (σ : Perm ι) (hσ : ∀ x,σ x≠x → IsEdge H (f (σ x)) (f x)) :
    ∀ n∈σ.cycleType,n%4=2 := by
  let G := primalGraph H
  let J := G.comap f
  let g : J →g G := ⟨f,fun {_ _} h=>h⟩
  have hc (u : ι) (q : J.Walk u u) (hq : q.IsCycle) : q.length%4=2 := by
    have hh := primal_cycle_mod H hB hcata (q.map g)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=g) f.injective).mpr hq)
    simpa only [SimpleGraph.Walk.length_map] using hh
  exact FluxPermCycle.Zz067 J hc σ
    (fun x hx=>(primal_adj _ _ _).mpr (hσ x hx))
theorem loaded_cata_body_compare (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v∈verts H,(cellsOf v∩H).card≤2)
    (θ : Vertex → Vertex → ℝ)
    (w w' : Vertex → Vertex → ℝ) (hw : ∀ u v,0≤w u v)
    (hwle : ∀ u v,w u v≤w' u v)
    (r r' : Vertex → ℝ) (hr : ∀ v,0≤r v) (hrle : ∀ v,r v≤r' v)
    (t : ℝ) (ht : 0≤t) :
    ‖(loadedShift H θ w r (Subtype.val : verts H→Vertex) t).det‖≤
    ‖(loadedShift H (fun _ _=>0) w' r' (Subtype.val : verts H→Vertex) t).det‖ := by
  classical
  let f : verts H ↪ Vertex := ⟨Subtype.val,Subtype.val_injective⟩
  let R (u v : verts H) := IsEdge H (f u) (f v)
  let amp (u v : verts H) := if u=v then (r (f u))^2 else t*w (f u) (f v)
  let amp' (u v : verts H) := if u=v then (r' (f u))^2 else t*w' (f u) (f v)
  have hnon (u v : verts H) : 0≤amp u v := by
    unfold amp
    split_ifs
    · positivity
    · exact mul_nonneg ht (hw _ _)
  have hle (u v : verts H) : amp u v≤amp' u v := by
    unfold amp amp'
    split_ifs
    · exact pow_le_pow_left₀ (hr _) (hrle _) 2
    · exact mul_le_mul_of_nonneg_left (hwle _ _) ht
  have hcyc (σ : Perm (verts H)) (hσ : ∀ i,σ i≠i→R (σ i) i) :
      ∀ n∈σ.cycleType,n%4=2 := cata_cycleType_embedding H hB hcata f σ hσ
  rw [Zz105,Zz105]
  change ‖(WeightedDet.weightedPhaseMatrix R amp (fun x y=>phaseZ θ (f x) (f y))).det‖≤
    ‖(WeightedDet.weightedPhaseMatrix R amp' (fun x y=>phaseZ (fun _ _=>0) (f x) (f y))).det‖
  simp only [show ∀ x y, phaseZ (fun _ _=>0) (f x) (f y)=1 by simp [phaseZ]]
  exact (WeightedDet.Zz395 R amp _ hnon
    (fun x y _=>phaseZ_norm θ (f x) (f y)) hcyc).trans
    (WeightedDet.Zz403 R amp amp' hnon hle hcyc)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
def coreProtected (H : Finset Cell) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H →
    unloadedAt W r (a,b,s) ∧ ∀ k,unloadedAt W r (terminal a b s k)
def awayFromCores (H : Finset Cell) (u : Vertex) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H →
    u≠(a,b,s) ∧ ∀ k,u≠terminal a b s k
def GoodLoadedBody (H : Finset Cell) : Prop :=
  ∀ (θ : Vertex → Vertex → ℝ), (∀ u v,θ v u= -θ u v) →
  ∀ (W W' : Vertex → Vertex → ℝ),
    (∀ u v,W v u=W u v) → (∀ u v,W' v u=W' u v) →
    (∀ u v,0≤W u v) → (∀ u v,W u v≤W' u v) →
  ∀ (r r' : Vertex → ℝ), (∀ u,1≤r u) → (∀ u,r u≤r' u) →
    coreProtected H W r → coreProtected H W' r' →
  ∀ t : ℝ,0<t →
    ‖(loadedShift H θ W r (Subtype.val : verts H→Vertex) t).det‖≤
    ‖(loadedShift H (fun _ _=>0) W' r' (Subtype.val : verts H→Vertex) t).det‖
theorem good_cata_body (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v∈verts H,(cellsOf v∩H).card≤2) : GoodLoadedBody H := by
  intro θ hθ W W' hW hW' hnon hle r r' hr hrle hp hp' t ht
  exact loaded_cata_body_compare H hB hcata θ W W' hnon hle r r'
    (fun u=>(by linarith only [hr u])) hrle t ht.le
lemma protected_restrict {H K : Finset Cell} (hle : K⊆H)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (hp : coreProtected H W r) :
    coreProtected K W r := by
  intro a b s h
  exact hp a b s (h.trans hle)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
lemma core_terminal_lace (a b : ℤ) (s : Bool) (k : Fin 3) : lace (a,b,s) (terminal a b s k) := by
  cases s <;> fin_cases k <;> simp [terminal,lace_up,lace_down]
theorem Zz076 (H : Finset Cell) (hp : edgeDisjointCores H)
    (a b c d : ℤ) (s t : Bool)
    (ha : cellsOf (a,b,s)⊆H) (hb : cellsOf (c,d,t)⊆H)
    (hn : (a,b,s)≠(c,d,t)) :
    ((a,b,s)≠(c,d,t) ∧ ∀ j,(a,b,s)≠terminal c d t j) ∧
      ∀ i,terminal a b s i≠(c,d,t) ∧
        ∀ j,terminal a b s i≠terminal c d t j := by
  have hno : ¬lace (a,b,s) (c,d,t) := by
    intro h
    have hc := lace_shared_card_two h
    have hc' := hp _ _ ha hb hn
    omega
  have hcenter (i : Fin 3) : terminal a b s i≠(c,d,t) := by
    intro e
    exact hno (e ▸ core_terminal_lace a b s i)
  have hrev (j : Fin 3) : (a,b,s)≠terminal c d t j := by
    intro e
    have H := core_terminal_lace c d t j
    rw [←e] at H
    have hcard := lace_shared_card_two H
    have hcard' := hp _ _ hb ha hn.symm
    omega
  refine ⟨⟨hn,hrev⟩,fun i=>⟨hcenter i,?_⟩⟩
  intro j e
  let w := terminal a b s i
  have hla : lace (a,b,s) w := core_terminal_lace a b s i
  have hlb : lace (c,d,t) w := by rw [show w=terminal c d t j from e];exact core_terminal_lace c d t j
  let A := cellsOf (a,b,s)∩cellsOf w
  let B := cellsOf (c,d,t)∩cellsOf w
  have hA : A.card=2 := lace_shared_card_two hla
  have hB : B.card=2 := lace_shared_card_two hlb
  have hw : cellsOf w⊆H :=
    Astra2.Zz000.Zz056
      H (cellsOf (a,b,s)) (cellsOf (c,d,t)) (cellsOf w) ha hb hA hB
      (hp _ _ ha hb hn) (cells_card w)
  have hbound := hp (a,b,s) w ha hw hla.1
  change A.card≤1 at hbound
  omega
theorem Zz075 (H : Finset Cell)
    (hp : edgeDisjointCores H) (a b : ℤ) (s : Bool) (htri : cellsOf (a,b,s)⊆H)
    (p : SharedCase.SectorPartition (coreCells a b s) H) (i : Fin 3) :
    awayFromCores (p.part i) (a,b,s) ∧
      ∀ j,awayFromCores (p.part i) (terminal a b s j) := by
  classical
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hn (c d : ℤ) (t : Bool) (h : cellsOf (c,d,t)⊆p.part i) :
      (a,b,s)≠(c,d,t) := by
    intro e
    obtain ⟨j,hji⟩ := exists_ne i
    have hmem : coreCells a b s j∈cellsOf (a,b,s) := by
      rw [←coreCells_image]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    rw [e] at hmem
    exact Finset.disjoint_left.mp (p.disj j i hji) (p.root_mem j) (h hmem)
  exact ⟨fun c d t h=>(Zz076 H hp a b c d s t htri
    (h.trans hsub) (hn c d t h)).1,
    fun j c d t h=>(Zz076 H hp a b c d s t htri
      (h.trans hsub) (hn c d t h)).2 j⟩
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators
def locallyIsolatedPair (H : Finset Cell) (u v : Vertex) : Prop :=
  ∀ w : Vertex,cellsOf w⊆H → w≠u → w≠v →
    (cellsOf u∩cellsOf w).card≤1 ∧ (cellsOf v∩cellsOf w).card≤1
lemma Zz124 (H : Finset Cell) {u v z w : Vertex}
    (hp : locallyIsolatedPair H u v) (hz : z=u∨z=v)
    (hw : cellsOf w⊆H) (hwu : w≠u) (hwv : w≠v)
    {x y : Cell} (hne : x≠y)
    (hxz : x∈cellsOf z) (hyz : y∈cellsOf z)
    (hxw : x∈cellsOf w) (hyw : y∈cellsOf w) : False := by
  have hc : ({x,y} : Finset Cell)⊆cellsOf z∩cellsOf w := by
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hxz,hyz,hxw,hyw]
  have hcard : ({x,y} : Finset Cell).card=2 := Finset.card_pair hne
  have hle := Finset.card_le_card hc
  obtain ⟨h1,h2⟩ := hp w hw hwu hwv
  rcases hz with rfl|rfl <;> omega
theorem selected_pair_cycle_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o))
    {u : Cell} (p : cellGraph.Walk u u) (hp : p.IsCycle)
    (hsup : ∀ w : Cell,w∈p.support→w∈H) :
    flag p (pairRoot a b o 0) (pairRoot a b o 2)=flag p (pairRoot a b o 0) (pairRoot a b o 3) ∧
    flag p (pairRoot a b o 1) (pairRoot a b o 2)=flag p (pairRoot a b o 1) (pairRoot a b o 3) ∧
    flag p (pairRoot a b o 2) (pairRoot a b o 3)=
      flag p (pairRoot a b o 0) (pairRoot a b o 3)+
      flag p (pairRoot a b o 1) (pairRoot a b o 3) := by
  classical
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := Zz068 p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel]
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    Zz079 H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  fin_cases o
  · change locallyIsolatedPair H (a,b,true) (a,b,false) at hiso
    have hn02 : ¬cellsOf (a,b-1,false)⊆H := by
      intro hf
      exact Zz124 H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a+1,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e02raw : h a b=U a b := by
      rw [←eH]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn02, add_zero]
    have e02 : flag p (a,b) (a+1,b)=U a b := by
      exact e02raw
    have hn03 : ¬cellsOf (a-1,b,false)⊆H := by
      intro hf
      exact Zz124 H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a,b+1)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e03raw : v a b=U a b := by
      rw [←eV]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn03, add_zero]
    have e03 : flag p (a,b) (a,b+1)=U a b := by
      exact e03raw
    have hn12 : ¬cellsOf (a+1,b,true)⊆H := by
      intro hf
      exact Zz124 H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b+1)) (y:=(a+1,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e12raw : v (a+1) b=D a b := by
      rw [←eV]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn12, zero_add]
    have e12 : flag p (a+1,b+1) (a+1,b)=D a b := by
      rw [flag_symm p (a+1,b+1) (a+1,b)]
      exact e12raw
    have hn13 : ¬cellsOf (a,b+1,true)⊆H := by
      intro hf
      exact Zz124 H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b+1)) (y:=(a,b+1)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e13raw : h a (b+1)=D a b := by
      rw [←eH]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn13, zero_add]
    have e13 : flag p (a+1,b+1) (a,b+1)=D a b := by
      rw [flag_symm p (a+1,b+1) (a,b+1)]
      exact e13raw
    have e23 : flag p (a+1,b) (a,b+1)=U a b+D a b := by
      exact (eD a b).symm
    change flag p (a,b) (a+1,b)=flag p (a,b) (a,b+1) ∧
      flag p (a+1,b+1) (a+1,b)=flag p (a+1,b+1) (a,b+1) ∧
      flag p (a+1,b) (a,b+1)=flag p (a,b) (a,b+1)+flag p (a+1,b+1) (a,b+1)
    simp only [e02,e03,e12,e13,e23, and_self]
  · change locallyIsolatedPair H (a,b,true) (a,b-1,false) at hiso
    have hn02 : ¬cellsOf (a-1,b,false)⊆H := by
      intro hf
      exact Zz124 H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e02raw : v a b=U a b := by
      rw [←eV]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn02, add_zero]
    have e02 : flag p (a,b+1) (a,b)=U a b := by
      rw [flag_symm p (a,b+1) (a,b)]
      exact e02raw
    have hn03 : ¬cellsOf (a,b,false)⊆H := by
      intro hf
      exact Zz124 H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a+1,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e03raw : d a b=U a b := by
      rw [←eD]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn03, add_zero]
    have e03 : flag p (a,b+1) (a+1,b)=U a b := by
      rw [flag_symm p (a,b+1) (a+1,b)]
      exact e03raw
    have hn12 : ¬cellsOf (a,b-1,true)⊆H := by
      intro hf
      exact Zz124 H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b-1)) (y:=(a,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e12raw : d a (b-1)=D a (b-1) := by
      rw [←eD]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn12, zero_add]
    have e12 : flag p (a+1,b-1) (a,b)=D a (b-1) := by
      simpa [d] using e12raw
    have hn13 : ¬cellsOf (a+1,b-1,true)⊆H := by
      intro hf
      exact Zz124 H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b-1)) (y:=(a+1,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e13raw : v (a+1) (b-1)=D a (b-1) := by
      rw [←eV]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn13, zero_add]
    have e13 : flag p (a+1,b-1) (a+1,b)=D a (b-1) := by
      simpa [v] using e13raw
    have e23 : flag p (a,b) (a+1,b)=U a b+D a (b-1) := by
      exact (eH a b).symm
    change flag p (a,b+1) (a,b)=flag p (a,b+1) (a+1,b) ∧
      flag p (a+1,b-1) (a,b)=flag p (a+1,b-1) (a+1,b) ∧
      flag p (a,b) (a+1,b)=flag p (a,b+1) (a+1,b)+flag p (a+1,b-1) (a+1,b)
    simp only [e02,e03,e12,e13,e23, and_self]
  · change locallyIsolatedPair H (a,b,true) (a-1,b,false) at hiso
    have hn02 : ¬cellsOf (a,b-1,false)⊆H := by
      intro hf
      exact Zz124 H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e02raw : h a b=U a b := by
      rw [←eH]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn02, add_zero]
    have e02 : flag p (a+1,b) (a,b)=U a b := by
      rw [flag_symm p (a+1,b) (a,b)]
      exact e02raw
    have hn03 : ¬cellsOf (a,b,false)⊆H := by
      intro hf
      exact Zz124 H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b+1)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e03raw : d a b=U a b := by
      rw [←eD]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn03, add_zero]
    have e03 : flag p (a+1,b) (a,b+1)=U a b := by
      exact e03raw
    have hn12 : ¬cellsOf (a-1,b,true)⊆H := by
      intro hf
      exact Zz124 H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a-1,b+1)) (y:=(a,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e12raw : d (a-1) b=D (a-1) b := by
      rw [←eD]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn12, zero_add]
    have e12 : flag p (a-1,b+1) (a,b)=D (a-1) b := by
      rw [flag_symm p (a-1,b+1) (a,b)]
      simpa [d] using e12raw
    have hn13 : ¬cellsOf (a-1,b+1,true)⊆H := by
      intro hf
      exact Zz124 H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a-1,b+1)) (y:=(a,b+1)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e13raw : h (a-1) (b+1)=D (a-1) b := by
      rw [←eH]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn13, zero_add]
    have e13 : flag p (a-1,b+1) (a,b+1)=D (a-1) b := by
      simpa [h] using e13raw
    have e23 : flag p (a,b) (a,b+1)=U a b+D (a-1) b := by
      exact (eV a b).symm
    change flag p (a+1,b) (a,b)=flag p (a+1,b) (a,b+1) ∧
      flag p (a-1,b+1) (a,b)=flag p (a-1,b+1) (a,b+1) ∧
      flag p (a,b) (a,b+1)=flag p (a+1,b) (a,b+1)+flag p (a-1,b+1) (a,b+1)
    simp only [e02,e03,e12,e13,e23, and_self]
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz002
open scoped SimpleGraph
theorem Zz059 {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (hG : G.Connected) (r : Fin n→V) (k : Fin n)
    (E : Set (Sym2 V))
    (hcut : ∀ x y : V,s(x,y)∈E→∃ i j : Fin n,x=r i∧y=r j)
    (hstar : ∀ i : Fin n,i≠k→(G.deleteEdges E).Adj (r i) (r k)) :
    (G.deleteEdges E).Connected := by
  classical
  let T := G.deleteEdges E
  have reachRoot (i : Fin n) : T.Reachable (r i) (r k) := by
    by_cases h : i=k
    · subst i;exact SimpleGraph.Reachable.rfl
    · exact (hstar i h).reachable
  have step (x y : V) (h : G.Adj x y) : T.Reachable x y := by
    by_cases hc : s(x,y)∈E
    · obtain ⟨i,j,rfl,rfl⟩ := hcut x y hc
      exact (reachRoot i).trans (reachRoot j).symm
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : T.Adj x y).reachable
  have lift {x y : V} (p : G.Walk x y) : T.Reachable x y := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h p ih => exact (step _ _ h).trans ih
  haveI := hG.nonempty
  refine ⟨fun x y=>?_⟩
  obtain ⟨p⟩ := hG x y
  exact lift p
theorem Zz272 {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (hG : G.Connected) (r : Fin n→V) (k : Fin n)
    (E : Set (Sym2 V))
    (hcut : ∀ x y : V,s(x,y)∈E→∃ i j : Fin n,x=r i∧y=r j) :
    ∀ x : V,∃ i : Fin n,(G.deleteEdges E).Reachable (r i) x := by
  classical
  let F := G.deleteEdges E
  have lift {x y : V} (p : G.Walk x y) :
      (∃ i : Fin n,F.Reachable (r i) x) → (∃ i : Fin n,F.Reachable (r i) y) := by
    induction p with
    | nil => exact id
    | @cons x y z h p ih =>
      rintro ⟨i,hi⟩
      by_cases hc : s(x,y)∈E
      · obtain ⟨j,l,_,rfl⟩ := hcut x y hc
        exact ih ⟨l,SimpleGraph.Reachable.rfl⟩
      · exact ih ⟨i,hi.trans (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : F.Adj x y).reachable⟩
  intro x
  obtain ⟨p⟩ := hG (r k) x
  exact lift p ⟨k,SimpleGraph.Reachable.rfl⟩
theorem Zz042 {V : Type*} {n : ℕ}
    (T : SimpleGraph V) (r : Fin n→V) (k : Fin n) (hr : Function.Injective r)
    (E : Set (Sym2 V))
    (hstar : ∀ i : Fin n,i≠k→T.Adj (r i) (r k))
    (hbridge : ∀ i : Fin n,i≠k→T.IsBridge s(r i,r k))
    (hcut : ∀ i : Fin n,i≠k→s(r i,r k)∈E) :
    ∀ i j : Fin n,i≠j→¬(T.deleteEdges E).Reachable (r i) (r j) := by
  classical
  let F := T.deleteEdges E
  have hn (i : Fin n) (hi : i≠k) : ¬F.Reachable (r i) (r k) := by
    intro h
    exact (SimpleGraph.isBridge_iff.mp (hbridge i hi))
      (h.mono (T.deleteEdges_anti (Set.singleton_subset_iff.mpr (hcut i hi))))
  intro i j hij hp
  by_cases hi : i=k
  · subst i;exact hn j hij.symm hp.symm
  · by_cases hj : j=k
    · subst j;exact hn i hi hp
    · have hne : s(r j,r k)≠s(r i,r k) := by
        intro he
        rw [Sym2.eq_iff] at he
        rcases he with ⟨e,_⟩|⟨e,_⟩
        · exact hij.symm (hr e)
        · exact hj (hr e)
      have hd : (T.deleteEdges {s(r i,r k)}).Adj (r j) (r k) :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hstar j hj,by simpa using hne⟩
      have hle : F≤T.deleteEdges {s(r i,r k)} :=
        T.deleteEdges_anti (Set.singleton_subset_iff.mpr (hcut i hi))
      exact (SimpleGraph.isBridge_iff.mp (hbridge i hi)) ((hp.mono hle).trans hd.reachable)
end Astra2.Zz002
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Astra2.Zz002
open scoped SimpleGraph BigOperators
def selectedPairRoot (H : Finset Cell) (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (i : Fin 4) : ↑(H : Set Cell) :=
  ⟨pairRoot a b o i,by
    have hm : pairRoot a b o i∈Finset.univ.image (pairRoot a b o) :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [pairRoot_image] at hm
    exact (Finset.mem_union.mp hm).elim (fun h=>hu h) (fun h=>hv h)⟩
theorem selected_pair_boundary_deleted_bridges (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (o : Fin 3) (hu : cellsOf (a,b,true)⊆H)
    (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o)) :
    let r := selectedPairRoot H a b o hu hv
    let T := (cellGraph.induce (H : Set Cell)).deleteEdges {s(r 0,r 3),s(r 1,r 3)}
    T.Connected ∧ ∀ i : Fin 4,i≠2→T.Adj (r i) (r 2) ∧ T.IsBridge s(r i,r 2) := by
  classical
  dsimp only
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedPairRoot H a b o hu hv
  let E : Set (Sym2 ↑(H : Set Cell)) := {s(r 0,r 3),s(r 1,r 3)}
  let T := G.deleteEdges E
  have hr : Function.Injective r := fun _ _ e=>pairRoot_injective a b o (congrArg Subtype.val e)
  have heSupport (x y : ↑(H : Set Cell)) (h : s(x,y)∈E) :
      ∃ i j : Fin 4,x=r i∧y=r j := by
    have E' : s(x,y)=s(r 0,r 3)∨s(x,y)=s(r 1,r 3) := by simpa [E] using h
    rcases E' with E'|E' <;> rw [Sym2.eq_iff] at E' <;>
      rcases E' with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact ⟨0,3,ex,ey⟩
    · exact ⟨3,0,ex,ey⟩
    · exact ⟨1,3,ex,ey⟩
    · exact ⟨3,1,ex,ey⟩
  have hstar (i : Fin 4) (hi : i≠2) : T.Adj (r i) (r 2) := by
    have hGadj : G.Adj (r i) (r 2) := (pairRoot_adj a b o i 2).mpr
      ⟨hi,by simp,by simp⟩
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hGadj,?_⟩
    intro h
    have h' : s(r i,r 2)=s(r 0,r 3)∨s(r i,r 2)=s(r 1,r 3) := by simpa [E] using h
    rcases h' with h'|h' <;> rw [Sym2.eq_iff] at h' <;>
      rcases h' with ⟨_,e⟩|⟨_,e⟩
    · exact (hr.ne (by decide : (2:Fin 4)≠3)) e
    · exact (hr.ne (by decide : (2:Fin 4)≠0)) e
    · exact (hr.ne (by decide : (2:Fin 4)≠3)) e
    · exact (hr.ne (by decide : (2:Fin 4)≠1)) e
  have hconn : T.Connected := Zz059 G hB.2.1 r 2 E heSupport hstar
  refine ⟨hconn,fun i hi=>⟨hstar i hi,?_⟩⟩
  apply (SimpleGraph.isBridge_iff_forall_cycle_notMem (T.mem_edgeSet.mpr (hstar i hi))).mpr
  intro u c hc he
  let φ : T →g cellGraph := ⟨Subtype.val, fun {_ _} h=>(SimpleGraph.deleteEdges_adj.mp h).1⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h=>Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w∈(c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have hflags := selected_pair_cycle_flags H hB a b o hu hv hiso p hp hsup
  have hmap (i j : Fin 4) :
      c.toSubgraph.Adj (r i) (r j) ↔
      p.toSubgraph.Adj (pairRoot a b o i) (pairRoot a b o j) := by
    change c.toSubgraph.Adj (r i) (r j) ↔
      (c.map φ).toSubgraph.Adj (φ (r i)) (φ (r j))
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    constructor
    · intro h; exact ⟨r i,r j,h,rfl,rfl⟩
    · rintro ⟨x,y,hxy,hx,hy⟩
      have ex : x=r i := Subtype.ext hx
      have ey : y=r j := Subtype.ext hy
      rwa [ex,ey] at hxy
  have hn03 : flag p (pairRoot a b o 0) (pairRoot a b o 3)=0 := by
    by_contra hn
    have hc' := (hmap 0 3).mpr ((flag_nonzero p _ _).mp hn)
    exact (SimpleGraph.deleteEdges_adj.mp (c.toSubgraph.adj_sub hc')).2 (by simp [E])
  have hn13 : flag p (pairRoot a b o 1) (pairRoot a b o 3)=0 := by
    by_contra hn
    have hc' := (hmap 1 3).mpr ((flag_nonzero p _ _).mp hn)
    exact (SimpleGraph.deleteEdges_adj.mp (c.toSubgraph.adj_sub hc')).2 (by simp [E])
  have ha := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
  fin_cases i
  · have H := (flag_nonzero p _ _).mpr ((hmap 0 2).mp ha)
    exact H (hflags.1.trans hn03)
  · have H := (flag_nonzero p _ _).mpr ((hmap 1 2).mp ha)
    exact H (hflags.2.1.trans hn13)
  · exact hi rfl
  · have H := (flag_nonzero p _ _).mpr ((hmap 2 3).mp ha.symm)
    exact H (by rw [hflags.2.2,hn03,hn13,add_zero])
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
lemma Zz320 {H : Finset Cell} {u v z w : Vertex}
    (hp : locallyIsolatedPair H u v) (hz : z=u∨z=v)
    (hwu : w≠u) (hwv : w≠v)
    {x y : Cell} (hxH : x∈H) (hne : x≠y)
    (hxz : x∈cellsOf z) (hyz : y∈cellsOf z)
    (hxw : x∈cellsOf w) (hyw : y∈cellsOf w) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj x d := by
  have hn : ¬cellsOf w⊆H := fun hw=>Zz124 H hp hz hw hwu hwv hne hxz hyz hxw hyw
  obtain ⟨d,hd,hout⟩ := Finset.not_subset.mp hn
  exact ⟨d,hout,sector_cells_adj hxw hd (fun e=>hout (e ▸ hxH))⟩
theorem selected_pair_root_outside_neighbor (H : Finset Cell) (a b : ℤ)
    (o : Fin 3) (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o)) (i : Fin 4) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj (pairRoot a b o i) d := by
  have hmem : pairRoot a b o i∈H := (selectedPairRoot H a b o hu hv i).property
  fin_cases o
  · change locallyIsolatedPair H (a,b,true) (a,b,false) at hiso
    fin_cases i
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b) d
      exact Zz320 hiso (Or.inl rfl) (w:=(a,b-1,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a+1,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b+1) d
      exact Zz320 hiso (Or.inr rfl) (w:=(a+1,b,true))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b+1)) (y:=(a+1,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b) d
      exact Zz320 hiso (Or.inl rfl) (w:=(a,b-1,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b+1) d
      exact Zz320 hiso (Or.inl rfl) (w:=(a-1,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
  · change locallyIsolatedPair H (a,b,true) (a,b-1,false) at hiso
    fin_cases i
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b+1) d
      exact Zz320 hiso (Or.inl rfl) (w:=(a-1,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b-1) d
      exact Zz320 hiso (Or.inr rfl) (w:=(a,b-1,true))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b-1)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b) d
      exact Zz320 hiso (Or.inl rfl) (w:=(a-1,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a,b+1)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b) d
      exact Zz320 hiso (Or.inl rfl) (w:=(a,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b+1)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
  · change locallyIsolatedPair H (a,b,true) (a-1,b,false) at hiso
    fin_cases i
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b) d
      exact Zz320 hiso (Or.inl rfl) (w:=(a,b-1,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a-1,b+1) d
      exact Zz320 hiso (Or.inr rfl) (w:=(a-1,b,true))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a-1,b+1)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b) d
      exact Zz320 hiso (Or.inl rfl) (w:=(a,b-1,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a+1,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b+1) d
      exact Zz320 hiso (Or.inl rfl) (w:=(a,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a+1,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
theorem Zz273 {n : ℕ} (H : Finset Cell) (hB : IsBenzenoid H)
    (part : Fin n → Finset Cell) (r : Fin n → Cell)
    (hroot : ∀ i,r i∈part i)
    (hcover : ∀ c : Cell,c∈H↔∃ i,c∈part i)
    (hdis : ∀ i j : Fin n,i≠j→Disjoint (part i) (part j))
    (hconn : ∀ i,(cellGraph.induce (part i : Set Cell)).Connected)
    (hout : ∀ i,∃ d : Cell,d∉H ∧ cellGraph.Adj (r i) d)
    (i : Fin n) : IsBenzenoid (part i) := by
  classical
  refine ⟨⟨r i,hroot i⟩,hconn i,?_⟩
  let S := part i
  have hs : S⊆H := fun c hc=>(hcover c).mpr ⟨i,hc⟩
  let L := cellGraph.induce (S : Set Cell)ᶜ
  let K := cellGraph.induce (H : Set Cell)ᶜ
  let f : K →g L := ⟨fun u=>⟨u.val,fun hu=>u.property (hs hu)⟩,fun {_ _} h=>h⟩
  have hreach (u : ↑(S : Set Cell)ᶜ) : ∃ v : ↑(H : Set Cell)ᶜ,L.Reachable u (f v) := by
    by_cases hu : u.val∈H
    · obtain ⟨j,hj⟩ := (hcover _).mp hu
      have hji : j≠i := by intro e; subst j; exact u.property hj
      let g : (cellGraph.induce (part j : Set Cell)) →g L :=
        ⟨fun x=>⟨x.val,fun hx=>Finset.disjoint_left.mp (hdis j i hji) x.property hx⟩,fun {_ _} h=>h⟩
      let x : ↑(part j : Set Cell) := ⟨u.val,hj⟩
      let y : ↑(part j : Set Cell) := ⟨r j,hroot j⟩
      have e : g x=u := Subtype.ext rfl
      have hx : L.Reachable u (g y) := by
        have h := (hconn j x y).map g
        rwa [e] at h
      obtain ⟨d,hd,had⟩ := hout j
      let v : ↑(H : Set Cell)ᶜ := ⟨d,hd⟩
      have h : L.Adj (g y) (f v) := had
      exact ⟨v,hx.trans h.reachable⟩
    · let v : ↑(H : Set Cell)ᶜ := ⟨u.val,hu⟩
      have e : f v=u := Subtype.ext rfl
      exact ⟨v,by rw [e]⟩
  haveI := hB.2.2.nonempty.map f
  refine ⟨?_⟩
  intro u v
  obtain ⟨x,hx⟩ := hreach u
  obtain ⟨y,hy⟩ := hreach v
  exact hx.trans (((hB.2.2 x y).map f).trans hy.symm)
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.Zz002
structure Zz009 {ι : Type*} (root : ι→Cell) (H : Finset Cell) where
  part : ι→Finset Cell
  root_mem : ∀ i,root i∈part i
  cover : ∀ c,c∈H↔∃ i,c∈part i
  disj : ∀ i j,i≠j→Disjoint (part i) (part j)
  cross : ∀ i j,i≠j→∀ u∈part i,∀ v∈part j,
    cellGraph.Adj u v → u=root i∧v=root j
theorem selected_pair_actual_root_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o)) :
    ∃ p : Zz009 (pairRoot a b o) H,
      ∀ i,IsBenzenoid (p.part i) ∧ (p.part i).card<H.card := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedPairRoot H a b o hu hv
  have hr : Function.Injective r := fun _ _ e=>pairRoot_injective a b o (congrArg Subtype.val e)
  let E : Set (Sym2 ↑(H : Set Cell)) := {s(r 0,r 3),s(r 1,r 3)}
  let T := G.deleteEdges E
  let E' : Set (Sym2 ↑(H : Set Cell)) := {e | ∃ i : Fin 4,i≠2∧e=s(r i,r 2)}
  let F := T.deleteEdges E'
  have hdata := selected_pair_boundary_deleted_bridges H hB a b o hu hv hiso
  change T.Connected ∧ ∀ i : Fin 4,i≠2→T.Adj (r i) (r 2) ∧ T.IsBridge s(r i,r 2) at hdata
  obtain ⟨hconnT,hstar⟩ := hdata
  have hsSupp (x y : ↑(H : Set Cell)) (h : s(x,y)∈E') :
      ∃ i j : Fin 4,x=r i∧y=r j := by
    obtain ⟨i,hi,e⟩ := h
    rw [Sym2.eq_iff] at e
    rcases e with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact ⟨i,2,ex,ey⟩
    · exact ⟨2,i,ex,ey⟩
  have hE (x y : ↑(H : Set Cell)) (h : s(x,y)∈E) :
      ∃ i j : Fin 4,x=r i∧y=r j := by
    have e : s(x,y)=s(r 0,r 3)∨s(x,y)=s(r 1,r 3) := by simpa [E] using h
    rcases e with e|e <;> rw [Sym2.eq_iff] at e <;>
      rcases e with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact ⟨0,3,ex,ey⟩
    · exact ⟨3,0,ex,ey⟩
    · exact ⟨1,3,ex,ey⟩
    · exact ⟨3,1,ex,ey⟩
  have hsep := Zz042 T r 2 hr E'
    (fun i hi=>(hstar i hi).1) (fun i hi=>(hstar i hi).2) (fun i hi=>⟨i,hi,rfl⟩)
  have hcover := Zz272 T hconnT r 2 E' hsSupp
  let part : Fin 4→Finset Cell := fun i=>componentCells H F (r i)
  have hroot (i : Fin 4) : pairRoot a b o i∈part i :=
    mem_componentCells.mpr ⟨(r i).property,SimpleGraph.Reachable.rfl⟩
  have hall (c : Cell) : c∈H↔∃ i,c∈part i := by
    constructor
    · intro hc
      obtain ⟨i,hi⟩ := hcover ⟨c,hc⟩
      exact ⟨i,mem_componentCells.mpr ⟨hc,hi⟩⟩
    · rintro ⟨i,hi⟩
      exact (mem_componentCells.mp hi).choose
  have hd (i j : Fin 4) (hne : i≠j) : Disjoint (part i) (part j) := by
    apply Finset.disjoint_left.mpr
    intro c hi hj
    obtain ⟨hc,hi⟩ := mem_componentCells.mp hi
    obtain ⟨hc',hj⟩ := mem_componentCells.mp hj
    exact hsep i j hne (hi.trans hj.symm)
  have hrootUnique (k : Fin 4) (c : Cell) (hc : c∈part k)
      (hm : ∃ l : Fin 4,c=pairRoot a b o l) : c=pairRoot a b o k := by
    obtain ⟨l,hl⟩ := hm
    have e : l=k := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd l k hn) (hroot l) (hl ▸ hc)
    rw [hl,e]
  have hcross (i j : Fin 4) (hne : i≠j) (u : Cell) (hu' : u∈part i)
      (v : Cell) (hv' : v∈part j) (had : cellGraph.Adj u v) :
      u=pairRoot a b o i ∧ v=pairRoot a b o j := by
    obtain ⟨huH,huF⟩ := mem_componentCells.mp hu'
    obtain ⟨hvH,hvF⟩ := mem_componentCells.mp hv'
    let x : ↑(H : Set Cell) := ⟨u,huH⟩
    let y : ↑(H : Set Cell) := ⟨v,hvH⟩
    have hnr : ¬F.Reachable x y := fun h=>hsep i j hne (huF.trans (h.trans hvF.symm))
    have hb : ∃ k l : Fin 4,x=r k∧y=r l := by
      by_cases hc : s(x,y)∈E
      · exact hE x y hc
      · have ht : T.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨had,hc⟩
        by_cases hc' : s(x,y)∈E'
        · exact hsSupp x y hc'
        · exact False.elim (hnr (SimpleGraph.deleteEdges_adj.mpr ⟨ht,hc'⟩ : F.Adj x y).reachable)
    obtain ⟨k,l,ex,ey⟩ := hb
    exact ⟨hrootUnique i u hu' ⟨k,congrArg Subtype.val ex⟩,
      hrootUnique j v hv' ⟨l,congrArg Subtype.val ey⟩⟩
  let p : Zz009 (pairRoot a b o) H := ⟨part,hroot,hall,hd,hcross⟩
  have hle : F≤G := (T.deleteEdges_le _).trans (G.deleteEdges_le _)
  have hconn (i : Fin 4) : (cellGraph.induce (part i : Set Cell)).Connected :=
    Zz058 hle (r i)
  have hout (i : Fin 4) := selected_pair_root_outside_neighbor H a b o hu hv hiso i
  refine ⟨p,?_⟩
  intro i
  have hsub : part i⊆H := fun c hc=>(hall c).mpr ⟨i,hc⟩
  refine ⟨Zz273 H hB part (pairRoot a b o) hroot hall hd hconn hout i,?_⟩
  apply Finset.card_lt_card
  obtain ⟨j,hji⟩ := exists_ne i
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro e
  change part i=H at e
  have hm : pairRoot a b o j∈H := (r j).property
  rw [←e] at hm
  exact Finset.disjoint_left.mp (hd j i hji) (hroot j) hm
end Astra2.Zz001.Geometry.Zz007
end
section
namespace Astra2.Zz001.Geometry.Zz007
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset
theorem pair_root_shared_vertex_page0 (a b : ℤ) (i j : Fin 4) (hij : i≠j)
    (w : Vertex) (hi : pairRoot a b 0 i∈cellsOf w)
    (hj : pairRoot a b 0 j∈cellsOf w) :
    ∃ k : Fin 4 ⊕ Fin 2, w=pairGlobalVertex a b 0 k := by
  obtain ⟨x,y,t⟩ := w
  rw [Sum.exists]
  fin_cases i <;> fin_cases j <;> cases t <;>
    simp_all [pairRoot,pairGlobalVertex,pairPort,pairCenter,pairLower,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega
end Astra2.Zz001.Geometry.Zz007
end

end ClusterBaseC

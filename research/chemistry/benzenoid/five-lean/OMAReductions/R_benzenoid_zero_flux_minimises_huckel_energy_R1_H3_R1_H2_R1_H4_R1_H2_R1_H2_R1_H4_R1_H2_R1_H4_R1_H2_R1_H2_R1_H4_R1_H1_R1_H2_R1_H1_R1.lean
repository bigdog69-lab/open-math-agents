import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib
/- The actual arbitrary-size protected weighted comparison is separated into two native four-center joins, the full no-four-path weighted base, and the lattice induction. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
def H1 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let K (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let B (H:Finset C):Prop:=∀ u v w z:V,f H u→f H v→f H w→f H z→u≠w→v≠z→u≠z→L u v→L v w→L w z→K H ({u,v,w,z}:Finset V)
  let J (F:ℤ→ℤ→Finset V):Prop:=∀ H,IsBenzenoid H→∀ a b:ℤ,K H (F a b)→(∀ A:Finset C,A⊆H→A.card<H.card→IsBenzenoid A→G A)→G H
  J (fun a b=>{(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)})
def H2 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let K (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let B (H:Finset C):Prop:=∀ u v w z:V,f H u→f H v→f H w→f H z→u≠w→v≠z→u≠z→L u v→L v w→L w z→K H ({u,v,w,z}:Finset V)
  let J (F:ℤ→ℤ→Finset V):Prop:=∀ H,IsBenzenoid H→∀ a b:ℤ,K H (F a b)→(∀ A:Finset C,A⊆H→A.card<H.card→IsBenzenoid A→G A)→G H
  J (fun a b=>{(a,b,false),(a,b+1,false),(a,b+1,true),(a+1,b,true)})
def H3 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let K (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let B (H:Finset C):Prop:=∀ u v w z:V,f H u→f H v→f H w→f H z→u≠w→v≠z→u≠z→L u v→L v w→L w z→K H ({u,v,w,z}:Finset V)
  let N (H:Finset C):Prop:=∀ u v w z:V,f H u→f H v→f H w→f H z→u≠w→v≠z→u≠z→L u v→L v w→L w z→False
  ∀ H:Finset C,IsBenzenoid H→N H→G H
def H4 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let K (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let B (H:Finset C):Prop:=∀ u v w z:V,f H u→f H v→f H w→f H z→u≠w→v≠z→u≠z→L u v→L v w→L w z→K H ({u,v,w,z}:Finset V)
  let N (H:Finset C):Prop:=∀ u v w z:V,f H u→f H v→f H w→f H z→u≠w→v≠z→u≠z→L u v→L v w→L w z→False
  let J (F:ℤ→ℤ→Finset V):Prop:=∀ H,IsBenzenoid H→∀ a b:ℤ,K H (F a b)→(∀ A:Finset C,A⊆H→A.card<H.card→IsBenzenoid A→G A)→G H
  J (fun a b=>{(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)})→J (fun a b=>{(a,b,false),(a,b+1,false),(a,b+1,true),(a+1,b,true)})→(∀ H:Finset C,IsBenzenoid H→N H→G H)→∀ H:Finset C,IsBenzenoid H→B H→G H

theorem main : H1 → H2 → H3 → H4 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro hs hb hn hi
  exact hi hs hb hn
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

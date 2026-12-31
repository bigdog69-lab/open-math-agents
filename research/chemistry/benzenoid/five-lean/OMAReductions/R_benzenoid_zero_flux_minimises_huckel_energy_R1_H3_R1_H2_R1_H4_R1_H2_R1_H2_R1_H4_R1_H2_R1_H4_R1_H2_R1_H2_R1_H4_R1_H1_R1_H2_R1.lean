import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib
/- Exact weighted closed-four base, local five-center fork join conditional on the original scalar comparison, and physical arbitrary-size structural induction. The sparse matrix spelling is verified entrywise against the original literal twelve-vertex matrix. Credit: @nlhoahiep (problem), merged reduction authors, @damred. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
private theorem sparse_matrix_eq (v:Fin 18→ℝ)(θ:Fin 7→ℝ) :
    (fun i j:Fin 12=>let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let E (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 4+d 5|7=>1+d 2+d 8|8=>1+d 6|9=>1+d 8+d 9|10=>1+d 12|11=>1+d 10+d 13|_=>1) else if (min i j,max i j)∈([(0,1),(0,2),(0,4),(1,5),(1,7),(2,6),(2,8),(3,4),(3,10),(3,11),(4,9)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>d 4*E 1|5,7=>-(d 3*E 0)|6,8=>-(d 7*E 2)|7,9=>d 8*E 3|8,10=>x*E 4|9,11=>-(I*(d 11*E 5))|10,11=>-(d 14*E 6)|_,_=>0) =
    (let I:=Complex.I;let x:=I*(v 0:ℂ);let d (i:Fin 18):ℂ:=((v 0)^2*v i:ℝ);let E (j:Fin 7) (s:ℤ):ℂ:=Complex.exp ((((s:ℝ)*θ j:ℝ):ℂ)*I);let p i j s:=d i*E j s;let y j s:=x*E j s;!![1,x,x,0,x,0,0,0,0,0,0,0;x,1,0,0,0,x,0,x,0,0,0,0;x,0,1,0,0,0,x,0,x,0,0,0;0,0,0,1,x,0,0,0,0,0,x,x;x,0,0,x,1,0,0,0,0,x,0,0;0,x,0,0,0,1+d 1+d 4,p 4 1 (1),-(p 3 0 (1)),0,0,0,0;0,0,x,0,0,p 4 1 (-1),1+d 4+d 5,0,-(p 7 2 (1)),0,0,0;0,x,0,0,0,-(p 3 0 (-1)),0,1+d 2+d 8,0,p 8 3 (1),0,0;0,0,x,0,0,0,-(p 7 2 (-1)),0,1+d 6,0,y 4 (1),0;0,0,0,0,x,0,0,p 8 3 (-1),0,1+d 8+d 9,0,-(I*(p 11 5 (1)));0,0,0,x,0,0,0,0,y 4 (-1),0,1+d 12,-(p 14 6 (1));0,0,0,x,0,0,0,0,0,-(I*(p 11 5 (-1))),-(p 14 6 (-1)),1+d 10+d 13] : Matrix (Fin 12) (Fin 12) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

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
  ∀ H:Finset C,IsBenzenoid H→B H→G H
def H2 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let J:=∀ H,IsBenzenoid H→∀ a b:ℤ,let A:Finset V:={(a,b,true),(a,b,false),(a+1,b,true),(a,b+1,true),(a+1,b,false)};((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ A:Finset (ℤ×ℤ),A⊆H→A.card<H.card→IsBenzenoid A→G A)→G H
  let Q (v:Fin 18→ℝ)(θ:Fin 7→ℝ)(i j:Fin 12):ℂ:=let I:=Complex.I;let x:=I*(v 0:ℂ);let d (k:Fin 18):ℂ:=((v 0)^2*v k:ℝ);let s:ℤ:=if i<j then 1 else -1;let E (k:Fin 7):ℂ:=Complex.exp ((((s:ℝ)*θ k:ℝ):ℂ)*I);if i=j then (match i.val with |5=>1+d 1+d 4|6=>1+d 4+d 5|7=>1+d 2+d 8|8=>1+d 6|9=>1+d 8+d 9|10=>1+d 12|11=>1+d 10+d 13|_=>1) else if (min i j,max i j)∈([(0,1),(0,2),(0,4),(1,5),(1,7),(2,6),(2,8),(3,4),(3,10),(3,11),(4,9)]:List (Fin 12×Fin 12)) then x else match (min i j).val,(max i j).val with |5,6=>d 4*E 1|5,7=>-(d 3*E 0)|6,8=>-(d 7*E 2)|7,9=>d 8*E 3|8,10=>x*E 4|9,11=>-(I*(d 11*E 5))|10,11=>-(d 14*E 6)|_,_=>0
  let S:=∀ (v:Fin 18→ℝ) (φ:Fin 7→ℝ),(∀ i,0≤v i)→(∀ p∈([(1,3),(2,3),(5,7),(6,7),(9,11),(10,11),(12,14),(13,14)]:List (Fin 18×Fin 18)),(v p.2)^2≤v p.1)→(∀ i,i≠0→v i≤((if i=3∨i=7∨i=14 then (1:ℚ)/2 else 1):ℝ))→v 1*v 2=v 15+(v 3)^2→v 5*v 6=v 16+(v 7)^2→v 12*v 13=v 17+(v 14)^2→(Matrix.det (Q v φ)).re≤(Matrix.det (Q v 0)).re
  S→J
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
  let J:=∀ H,IsBenzenoid H→∀ a b:ℤ,let A:Finset V:={(a,b,true),(a,b,false),(a+1,b,true),(a,b+1,true),(a+1,b,false)};((∀ u∈A,cellsOf u⊆H)∧∀ u∈A,∀ z:V,cellsOf z⊆H→z∉A→(cellsOf u∩cellsOf z).card≤1)→(∀ A:Finset (ℤ×ℤ),A⊆H→A.card<H.card→IsBenzenoid A→G A)→G H
  let E (H:Finset C):Prop:=∀ u v w z p,f H u→f H v→f H w→f H z→f H p→u≠w→v≠z→u≠z→L u v→L v w→L w z→p∉({u,v,w,z}:Finset V)→(L u p∨L v p∨L w p∨L z p)→K H ({u,v,w,z,p}:Finset V)
  let N (H:Finset C):Prop:=∀ u v w z p,f H u→f H v→f H w→f H z→f H p→u≠w→v≠z→w≠p→u≠p→L u v→L v w→L w z→L z p→False
  J→(∀ H:Finset C,IsBenzenoid H→B H→G H)→∀ H,IsBenzenoid H→E H→N H→∀ θ:V→V→ℝ,(∀ u v,θ v u= -θ u v)→traceAbs (hamiltonian H θ)≤traceAbs (hamiltonian H fun _ _=>0)

theorem main : H1 → H2 → H3 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro hb hj hi
  intro hs
  refine hi (hj ?_) hb
  intro v φ hn hl hc h0 h2 h6
  have eφ := congrArg (fun A : Matrix (Fin 12) (Fin 12) ℂ => A.det.re) (sparse_matrix_eq v φ)
  have e0 := congrArg (fun A : Matrix (Fin 12) (Fin 12) ℂ => A.det.re) (sparse_matrix_eq v 0)
  exact le_trans eφ.le (le_trans (hs v φ hn hl hc h0 h2 h6) e0.symm.le)
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1

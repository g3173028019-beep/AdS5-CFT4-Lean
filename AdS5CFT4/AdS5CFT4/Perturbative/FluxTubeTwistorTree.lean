import AdS5CFT4.Perturbative.FluxTubePentagonFourier
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Momentum-twistor determinants with a fixed orientation. See arXiv:1306.2058. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Heptagon
open Matrix Real Filter Set
open scoped Matrix Topology

def M2(c d:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  !![c⁻¹,0,0,d⁻¹-c⁻¹;0,c,0,0;0,c-d,d,d⁻¹-d;0,0,0,d⁻¹]
def invM2(c d:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  !![c,0,0,d-c;0,c⁻¹,0,0;0,c⁻¹-d⁻¹,d⁻¹,d-d⁻¹;0,0,0,d]
def M1(a b:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  !![a,0,0,0;0,a⁻¹,0,0;0,0,b⁻¹,0;0,0,0,b]

theorem actual_invM2 {c d:ℝ}(C:c≠0)(D:d≠0):M2 c d*invM2 c d=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [M2,invM2,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
    field_simp [C,D] <;>ring

theorem actual_Z4(c d:ℝ):![(-1:ℝ),1,-1,3] ᵥ*invM2 c d= ![-c,d⁻¹,-d⁻¹,c+d⁻¹+d]:=by
  funext i;fin_cases i <;>norm_num [invM2,vecMul,dotProduct,Fin.sum_univ_succ] <;>ring

theorem actual_Z5(c d:ℝ):![(0:ℝ),2,-1,1] ᵥ*invM2 c d= ![0,d⁻¹+c⁻¹,-d⁻¹,d⁻¹]:=by
  funext i;fin_cases i <;>norm_num [invM2,vecMul,dotProduct,Fin.sum_univ_succ] <;>ring

theorem actual_Z7(a b:ℝ):![(0:ℝ),1,1,0] ᵥ*M1 a b= ![0,a⁻¹,b⁻¹,0]:=by
  funext i;fin_cases i <;>norm_num [M1,vecMul,dotProduct,Fin.sum_univ_succ]

theorem actual_Z1(a b:ℝ):![(1:ℝ),0,1,1] ᵥ*M1 a b= ![a,0,b⁻¹,b]:=by
  funext i;fin_cases i <;>norm_num [M1,vecMul,dotProduct,Fin.sum_univ_succ]

def heptDet(a b c d:ℝ):ℝ:=
  (!![0,a⁻¹,b⁻¹,0;a,0,b⁻¹,b;-c,d⁻¹,-d⁻¹,c+d⁻¹+d;0,d⁻¹+c⁻¹,-d⁻¹,d⁻¹]:
    Matrix (Fin 4) (Fin 4) ℝ).det
def hexDet(a b:ℝ):ℝ:=
  (!![0,a⁻¹,b⁻¹,0;a,0,b⁻¹,b;-1,0,0,1;0,1,-1,1]:
    Matrix (Fin 4) (Fin 4) ℝ).det

def heptReduced(a b c d:ℝ):ℝ:=
  a*c+a/c+c/a+2*a*d+a*d^2/c+2*b*c+2*b*d+b^2*c/a
def hexReduced(a b:ℝ):ℝ:=a+a⁻¹+2*b+b^2/a

theorem actual_hept_reduced {a b c d:ℝ}(A:a≠0)(B:b≠0)(C:c≠0)(D:d≠0):
    -b*d*heptDet a b c d=heptReduced a b c d:=by
  unfold heptDet heptReduced
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply]
  field_simp [A,B,C,D] <;>ring

theorem actual_hex_reduced {a b:ℝ}(A:a≠0)(B:b≠0):
    -b*hexDet a b=hexReduced a b:=by
  unfold hexDet hexReduced
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply]
  field_simp [A,B] <;>ring

theorem actual_hept_limit(σ ρ:ℝ):
    Tendsto (fun x:ℝ×ℝ=>(heptReduced (exp σ) x.1 (exp ρ) x.2)⁻¹) (𝓝 ((0:ℝ),0)) (𝓝 (tree σ ρ)):=by
  have C:Continuous (fun x:ℝ×ℝ=>heptReduced (exp σ) x.1 (exp ρ) x.2):=by
    unfold heptReduced;fun_prop
  have E:heptReduced (exp σ) 0 (exp ρ) 0=exp (σ-ρ)+exp (ρ-σ)+exp (σ+ρ):=by
    unfold heptReduced
    simp [←exp_add,←exp_sub];ring
  have H:(heptReduced (exp σ) 0 (exp ρ) 0)≠0:=by rw [E];positivity
  have T:=C.continuousAt (x:=((0:ℝ),0))
  have K:=T.tendsto.inv₀ H
  simpa only [E,tree,one_div] using K

theorem actual_hex_limit(σ:ℝ):
    Tendsto (fun x:ℝ=>(hexReduced (exp σ) x)⁻¹) (𝓝 0) (𝓝 (1/(2*cosh σ))) :=by
  have C:Continuous (fun x:ℝ=>hexReduced (exp σ) x):=by unfold hexReduced;fun_prop
  have E:hexReduced (exp σ) 0=2*cosh σ:=by unfold hexReduced;rw [←exp_neg,cosh_eq];ring
  have H:hexReduced (exp σ) 0≠0:=by rw [E];positivity
  simpa only [E,one_div] using (C.continuousAt (x:=(0:ℝ))).tendsto.inv₀ H

theorem actual_hept_tree_geometry(σ ρ:ℝ):
    Tendsto (fun x:ℝ×ℝ=>(-(heptDet (exp σ) x.1 (exp ρ) x.2))⁻¹/(x.1*x.2))
      (𝓝[Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)] ((0:ℝ),0)) (𝓝 (tree σ ρ)):=by
  apply (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) (actual_hept_limit σ ρ)).congr'
  filter_upwards [self_mem_nhdsWithin] with x X
  have B:x.1≠0:=X.1.ne'
  have D:x.2≠0:=X.2.ne'
  rw [←actual_hept_reduced (exp_pos σ).ne' B (exp_pos ρ).ne' D,
    show -x.1*x.2*heptDet (exp σ) x.1 (exp ρ) x.2=
      (x.1*x.2)*(-(heptDet (exp σ) x.1 (exp ρ) x.2)) by ring,mul_inv,div_eq_mul_inv]
  ring

theorem actual_hex_tree_geometry(σ:ℝ):
    Tendsto (fun x:ℝ=>(-(hexDet (exp σ) x))⁻¹/x)
      (𝓝[Ioi (0:ℝ)] (0:ℝ)) (𝓝 (1/(2*cosh σ))):=by
  apply (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) (actual_hex_limit σ)).congr'
  filter_upwards [self_mem_nhdsWithin] with x X
  rw [←actual_hex_reduced (exp_pos σ).ne' X.ne',
    show -x*hexDet (exp σ) x=x*(-hexDet (exp σ) x) by ring,mul_inv,div_eq_mul_inv]
  ring

#print axioms actual_invM2
#print axioms actual_hept_reduced
#print axioms actual_hept_tree_geometry
#print axioms actual_hex_tree_geometry
end AdS5CFT4.Perturbative.FluxTube.Heptagon

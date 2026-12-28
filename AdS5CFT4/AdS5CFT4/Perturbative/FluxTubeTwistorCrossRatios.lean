import AdS5CFT4.Perturbative.FluxTubeTwistorTree

/-! Actual six-point dual cross ratios from the displayed BSV
(156),(157) fixed-azimuth twistor chart. The finite collinear
deformation is measured, not merely the previously proved
universal boundary relation. All complementary brackets refer
to the original selected consecutive cusp configuration. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FluxTube.Heptagon
open Matrix Real
open scoped Matrix

def hexZ(a b:ℝ):Matrix (Fin 7) (Fin 4) ℝ:=
  !![0,0,0,0;a,0,b⁻¹,b;1,0,0,0;-1,0,0,1;0,1,-1,1;0,1,0,0;0,a⁻¹,b⁻¹,0]
def bracket(a b:ℝ)(i j k l:Fin 7):ℝ:=
  Matrix.det (fun r s:Fin 4=>![hexZ a b i,hexZ a b j,hexZ a b k,hexZ a b l] r s)
def D(a b:ℝ):ℝ:=1+a^2+2*a*b+b^2
def u1(a b:ℝ):ℝ:=
    bracket a b 1 2 3 4*bracket a b 6 1 4 5/(bracket a b 4 5 1 2*bracket a b 6 1 3 4)
def u2(a b:ℝ):ℝ:=
    bracket a b 1 2 5 6*bracket a b 2 3 4 5/(bracket a b 1 2 4 5*bracket a b 5 6 2 3)
def u3(a b:ℝ):ℝ:=
    bracket a b 2 3 6 1*bracket a b 3 4 5 6/(bracket a b 2 3 5 6*bracket a b 6 1 3 4)

theorem B2361 {a b:ℝ}(A:0<a)(B:0<b):
    bracket a b 2 3 6 1=1/(a*b):=by
  change (!![1,0,0,0;-1,0,0,1;0,a⁻¹,b⁻¹,0;a,0,b⁻¹,b]:Matrix (Fin 4) (Fin 4) ℝ).det=_
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply] <;>
    field_simp [A.ne',B.ne'] <;>ring

theorem B3456 {a b:ℝ}(A:0<a)(B:0<b):
    bracket a b 3 4 5 6=-1/b:=by
  change (!![-1,0,0,1;0,1,-1,1;0,1,0,0;0,a⁻¹,b⁻¹,0]:Matrix (Fin 4) (Fin 4) ℝ).det=_
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply] <;>
    field_simp [A.ne',B.ne'] <;>ring

theorem B2356 {a b:ℝ}(A:0<a)(B:0<b):
    bracket a b 2 3 5 6=1/b:=by
  change (!![1,0,0,0;-1,0,0,1;0,1,0,0;0,a⁻¹,b⁻¹,0]:Matrix (Fin 4) (Fin 4) ℝ).det=_
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply] <;>
    field_simp [A.ne',B.ne'] <;>ring

theorem B1256 {a b:ℝ}(A:0<a)(B:0<b):
    bracket a b 1 2 5 6=-1:=by
  change (!![a,0,b⁻¹,b;1,0,0,0;0,1,0,0;0,a⁻¹,b⁻¹,0]:Matrix (Fin 4) (Fin 4) ℝ).det=_
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply] <;>
    field_simp [A.ne',B.ne'] <;>ring

theorem B2345 {a b:ℝ}(A:0<a)(B:0<b):
    bracket a b 2 3 4 5=1:=by
  change (!![1,0,0,0;-1,0,0,1;0,1,-1,1;0,1,0,0]:Matrix (Fin 4) (Fin 4) ℝ).det=_
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply] <;>
    field_simp [A.ne',B.ne'] <;>ring

theorem B1245 {a b:ℝ}(A:0<a)(B:0<b):
    bracket a b 1 2 4 5=-(b^2+1)/b:=by
  change (!![a,0,b⁻¹,b;1,0,0,0;0,1,-1,1;0,1,0,0]:Matrix (Fin 4) (Fin 4) ℝ).det=_
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply] <;>
    field_simp [A.ne',B.ne'] <;>ring

theorem B5623 {a b:ℝ}(A:0<a)(B:0<b):
    bracket a b 5 6 2 3=1/b:=by
  change (!![0,1,0,0;0,a⁻¹,b⁻¹,0;1,0,0,0;-1,0,0,1]:Matrix (Fin 4) (Fin 4) ℝ).det=_
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply] <;>
    field_simp [A.ne',B.ne'] <;>ring

theorem B1234 {a b:ℝ}(A:0<a)(B:0<b):
    bracket a b 1 2 3 4=-1/b:=by
  change (!![a,0,b⁻¹,b;1,0,0,0;-1,0,0,1;0,1,-1,1]:Matrix (Fin 4) (Fin 4) ℝ).det=_
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply] <;>
    field_simp [A.ne',B.ne'] <;>ring

theorem B6145 {a b:ℝ}(A:0<a)(B:0<b):
    bracket a b 6 1 4 5=-a/b:=by
  change (!![0,a⁻¹,b⁻¹,0;a,0,b⁻¹,b;0,1,-1,1;0,1,0,0]:Matrix (Fin 4) (Fin 4) ℝ).det=_
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply] <;>
    field_simp [A.ne',B.ne'] <;>ring

theorem B4512 {a b:ℝ}(A:0<a)(B:0<b):
    bracket a b 4 5 1 2=-(b^2+1)/b:=by
  change (!![0,1,-1,1;0,1,0,0;a,0,b⁻¹,b;1,0,0,0]:Matrix (Fin 4) (Fin 4) ℝ).det=_
  norm_num [det_succ_row_zero,det_fin_three,Fin.sum_univ_succ,Fin.succAbove,submatrix_apply] <;>
    field_simp [A.ne',B.ne'] <;>ring

theorem B6314 {a b:ℝ}(A:0<a)(B:0<b):bracket a b 6 1 3 4= -D a b/(a*b):=by
  change hexDet a b=_
  have K:=actual_hex_reduced A.ne' B.ne'
  have H:a*hexReduced a b=D a b:=by unfold hexReduced D;field_simp [A.ne'];ring
  apply (eq_div_iff (mul_ne_zero A.ne' B.ne')).mpr
  calc
    _= -(a*(-b*hexDet a b)):=by ring
    _=_:=by rw [K,H]

theorem actual_u1 {a b:ℝ}(A:0<a)(B:0<b):
    u1 a b=a^2/((1+b^2)*D a b):=by
  unfold u1
  rw [B1234 A B,B6145 A B,B4512 A B,B6314 A B]
  have E:0<D a b:=by unfold D;positivity
  field_simp [A.ne',B.ne',E.ne',show 1+b^2≠0 by positivity,show b^2+1≠0 by positivity] <;>ring

theorem actual_u2 {a b:ℝ}(A:0<a)(B:0<b):u2 a b=b^2/(1+b^2):=by
  unfold u2;rw [B1256 A B,B2345 A B,B1245 A B,B5623 A B]
  field_simp [A.ne',B.ne',show 1+b^2≠0 by positivity,show b^2+1≠0 by positivity] <;>ring

theorem actual_u3 {a b:ℝ}(A:0<a)(B:0<b):u3 a b=1/D a b:=by
  unfold u3;rw [B2361 A B,B3456 A B,B2356 A B,B6314 A B]
  have E:0<D a b:=by unfold D;positivity
  field_simp [A.ne',B.ne',E.ne'] <;>ring

theorem actual_Gram_edge {a b:ℝ}(A:0<a)(B:0<b):
    1-u1 a b-u2 a b-u3 a b=2*a*b/((1+b^2)*D a b)∧
      (1-u1 a b-u2 a b-u3 a b)^2=4*u1 a b*u2 a b*u3 a b:=by
  rw [actual_u1 A B,actual_u2 A B,actual_u3 A B]
  have E:0<D a b:=by unfold D;positivity
  constructor <;>field_simp [E.ne',show 1+b^2≠0 by positivity] <;>unfold D <;>ring

theorem actual_twistor_tree_ratio {a b:ℝ}(A:0<a)(B:0<b):
    (-hexDet a b)⁻¹=b*a*u3 a b:=by
  rw [actual_u3 A B]
  have E:0<D a b:=by unfold D;positivity
  have K:=actual_hex_reduced A.ne' B.ne'
  have H:a*hexReduced a b=D a b:=by
    unfold hexReduced D;field_simp [A.ne'];ring
  have T:-hexDet a b=D a b/(a*b):=by
    apply (eq_div_iff (mul_ne_zero A.ne' B.ne')).mpr
    calc
      _=a*(-b*hexDet a b):=by ring
      _=_:=by rw [K,H]
  rw [T];field_simp [A.ne',B.ne',E.ne'] <;>ring

#print axioms actual_u1
#print axioms actual_Gram_edge
#print axioms actual_twistor_tree_ratio
end AdS5CFT4.Perturbative.FluxTube.Heptagon

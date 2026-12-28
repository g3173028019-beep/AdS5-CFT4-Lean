import AdS5CFT4.Moduli.STUHorizon
import Mathlib.LinearAlgebra.Matrix.Block
/-! Actual ingoing STU shear perturbation with a regular spatial
Killing fibre. The exact triangular shear coordinate frame
dy→dy+ε(s dv+t dr) gives the correct original metric derivative,
exact inverse and volume, including at the genuine horizon f=0.
No division by the horizon lapse occurs. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open Matrix
open scoped BigOperators
abbrev Ix:=Fin 5
abbrev Mat:=Matrix Ix Ix ℝ
def base(f c x:ℝ):Mat:=!![-f,c,0,0,0;c,0,0,0,0;0,0,x,0,0;0,0,0,x,0;0,0,0,0,x]
def baseInverse(f c x:ℝ):Mat:=!![0,1/c,0,0,0;1/c,f/c^2,0,0,0;0,0,1/x,0,0;0,0,0,1/x,0;0,0,0,0,1/x]
def frame(s t ε:ℝ):Mat:=!![1,0,0,0,0;0,1,0,0,0;ε*s,ε*t,1,0,0;0,0,0,1,0;0,0,0,0,1]
def metric(f c x s t ε:ℝ):Mat:=(frame s t ε)ᵀ*base f c x*frame s t ε
def inverse(f c x s t ε:ℝ):Mat:=frame s t (-ε)*baseInverse f c x*(frame s t (-ε))ᵀ

theorem base_inverse(f c x:ℝ)(hc:c≠0)(hx:x≠0):
    baseInverse f c x*base f c x=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [base,baseInverse,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
    field_simp [hc,hx] <;>ring
theorem frame_inverse(s t ε:ℝ):frame s t (-ε)*frame s t ε=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [frame,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>ring
theorem frame_inverse_right(s t ε:ℝ):frame s t ε*frame s t (-ε)=1:=by
  simpa using frame_inverse s t (-ε)
theorem actual_inverse(f c x s t ε:ℝ)(hc:c≠0)(hx:x≠0):
    (metric f c x s t ε)⁻¹=inverse f c x s t ε:=by
  apply Matrix.inv_eq_left_inv
  have F:(frame s t (-ε))ᵀ*(frame s t ε)ᵀ=1:=by
    rw [←Matrix.transpose_mul,frame_inverse_right,transpose_one]
  unfold metric inverse
  have E:frame s t (-ε)*baseInverse f c x*(frame s t (-ε))ᵀ*
      ((frame s t ε)ᵀ*base f c x*frame s t ε)=
    frame s t (-ε)*baseInverse f c x*((frame s t (-ε))ᵀ*(frame s t ε)ᵀ)*base f c x*frame s t ε:=by
    simp only [Matrix.mul_assoc]
  rw [E,F,mul_one,Matrix.mul_assoc (frame s t (-ε)),base_inverse f c x hc hx,mul_one,frame_inverse]

theorem frame_det(s t ε:ℝ):(frame s t ε).det=1:=by
  have H:(frame s t ε).IsLowerTriangular:=by
    intro i j h
    change i<j at h
    fin_cases i <;>fin_cases j <;>norm_num at h <;> norm_num [frame]
  rw [Matrix.det_of_isLowerTriangular _ H]
  norm_num [frame,Fin.prod_univ_succ]
theorem base_det(f c x:ℝ):(base f c x).det= -c^2*x^3:=by
  rw [Matrix.det_succ_row_zero]
  norm_num [base,Fin.sum_univ_succ,Matrix.submatrix_apply,
    Matrix.det_succ_row_zero,Fin.succAbove] <;> ring

theorem actual_det(f c x s t ε:ℝ):(metric f c x s t ε).det= -c^2*x^3:=by
  unfold metric
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,frame_det,base_det,one_mul,mul_one]
def volume(c x:ℝ):ℝ:=c*x*Real.sqrt x
theorem actual_volume(f c x s t ε:ℝ)(hc:0<c)(hx:0<x):
    Real.sqrt (-(metric f c x s t ε).det)=volume c x:=by
  rw [actual_det,show -(-c^2*x^3)=c^2*x^3 by ring]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by unfold volume;positivity)).mpr
  unfold volume
  rw [mul_pow,mul_pow,Real.sq_sqrt hx.le]
  ring

theorem inverse_row_r(f c x s t ε:ℝ):
    inverse f c x s t ε 1 0=1/c ∧inverse f c x s t ε 1 1=f/c^2 ∧
    inverse f c x s t ε 1 2= -ε*(s/c+f*t/c^2) ∧
    inverse f c x s t ε 1 3=0∧inverse f c x s t ε 1 4=0:=by
  norm_num [inverse,baseInverse,frame,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ]
  ring
theorem inverse_row_y(f c x s t ε:ℝ):
    inverse f c x s t ε 2 0= -ε*t/c ∧inverse f c x s t ε 2 1= -ε*(s/c+f*t/c^2) ∧
    inverse f c x s t ε 2 2=1/x+ε^2*(2*s*t/c+f*t^2/c^2) ∧
    inverse f c x s t ε 2 3=0∧inverse f c x s t ε 2 4=0:=by
  norm_num [inverse,baseInverse,frame,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ]
  constructor
  · ring
  · constructor <;> ring
theorem inverse_row_v(f c x s t ε:ℝ):
    inverse f c x s t ε 0 0=0 ∧inverse f c x s t ε 0 1=1/c ∧
    inverse f c x s t ε 0 2= -ε*t/c ∧inverse f c x s t ε 0 3=0∧inverse f c x s t ε 0 4=0:=by
  norm_num [inverse,baseInverse,frame,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ]
  ring
#print axioms actual_inverse
#print axioms actual_volume
#print axioms inverse_row_r
#print axioms inverse_row_y
end AdS5CFT4.Gauge.STUDC

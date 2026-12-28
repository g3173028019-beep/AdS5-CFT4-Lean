import AdS5CFT4.Perturbative.NarainCircleMomentum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! True Euclidean unit torus with metric |dσ1+τ dσ2|²,
τ=x+iy, y>0. A chosen compact scalar winding saddle lifts
to X=2πR(mσ1+nσ2); we compute the original Polyakov action
from metric inverse, actual derivatives and unit-square integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain
open Real Matrix MeasureTheory

abbrev Mat2:=Matrix (Fin 2) (Fin 2) ℝ

def torusMetric(x y:ℝ):Mat2:=!![1,x;x,x^2+y^2]
def torusInverse(x y:ℝ):Mat2:=!![(x^2+y^2)/y^2,-x/y^2;-x/y^2,1/y^2]

theorem metric_det(x y:ℝ):(torusMetric x y).det=y^2:=by
  simp [torusMetric,Matrix.det_fin_two]
  ring

theorem metric_inverse(x y:ℝ)(h:y≠0):torusMetric x y*torusInverse x y=1:=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    simp [torusMetric,torusInverse,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two] <;>field_simp [h] <;>ring

theorem volume_density(x y:ℝ)(hy:0<y):Real.sqrt (torusMetric x y).det=y:=by
  rw [metric_det,Real.sqrt_sq hy.le]

def windingMap(R x0:ℝ)(m n:ℤ)(u v:ℝ):ℝ:=x0+period R*((m:ℝ)*u+(n:ℝ)*v)

theorem winding_boundary1(R x0:ℝ)(m n:ℤ)(u v:ℝ):
    windingMap R x0 m n (u+1) v-windingMap R x0 m n u v=period R*m:=by
  unfold windingMap
  ring

theorem winding_boundary2(R x0:ℝ)(m n:ℤ)(u v:ℝ):
    windingMap R x0 m n u (v+1)-windingMap R x0 m n u v=period R*n:=by
  unfold windingMap
  ring

theorem winding_deriv1(R x0:ℝ)(m n:ℤ)(u v:ℝ):
    HasDerivAt (fun t=>windingMap R x0 m n t v) (period R*m) u:=by
  unfold windingMap
  convert ((((hasDerivAt_id' u).const_mul (m:ℝ)).add_const ((n:ℝ)*v)).const_mul (period R)).const_add x0 using 1
  ring

theorem winding_deriv2(R x0:ℝ)(m n:ℤ)(u v:ℝ):
    HasDerivAt (fun t=>windingMap R x0 m n u t) (period R*n) v:=by
  unfold windingMap
  convert ((((hasDerivAt_id' v).const_mul (n:ℝ)).const_add ((m:ℝ)*u)).const_mul (period R)).const_add x0 using 1
  ring

def gradW(R x0:ℝ)(m n:ℤ)(u v:ℝ):Fin 2→ℝ:=
  ![deriv (fun t=>windingMap R x0 m n t v) u,deriv (fun t=>windingMap R x0 m n u t) v]

theorem gradW_eq(R x0:ℝ)(m n:ℤ)(u v:ℝ):gradW R x0 m n u v=![period R*m,period R*n]:=by
  simp [gradW,(winding_deriv1 R x0 m n u v).deriv,(winding_deriv2 R x0 m n u v).deriv]

def actionDensity(R α x y x0:ℝ)(m n:ℤ)(u v:ℝ):ℝ:=
  Real.sqrt (torusMetric x y).det/(4*Real.pi*α)*
   (∑i:Fin 2,∑j:Fin 2,torusInverse x y i j*gradW R x0 m n u v i*gradW R x0 m n u v j)

def windingQuadratic(x y:ℝ)(m n:ℤ):ℝ:=((n:ℝ)-(m:ℝ)*x)^2+((m:ℝ)*y)^2
def windingAction(R α x y:ℝ)(m n:ℤ):ℝ:=Real.pi*R^2/(α*y)*windingQuadratic x y m n

theorem density_eq(R x y x0:ℝ){α:ℝ}(hα:0<α)(hy:0<y)(m n:ℤ)(u v:ℝ):
    actionDensity R α x y x0 m n u v=windingAction R α x y m n:=by
  unfold actionDensity windingAction windingQuadratic
  rw [volume_density x y hy,gradW_eq]
  simp only [torusInverse,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  simp [period]
  field_simp [hα.ne',hy.ne',Real.pi_ne_zero]
  ring

/-- Original measured Polyakov action over both unit-period
worldsheet coordinates, retaining the full shear Re τ. -/
theorem measured_winding_action(R x y x0:ℝ){α:ℝ}(hα:0<α)(hy:0<y)(m n:ℤ):
    (∫ u in (0:ℝ)..1,∫v in (0:ℝ)..1,actionDensity R α x y x0 m n u v)=
    windingAction R α x y m n:=by
  simp_rw [density_eq R x y x0 hα hy m n]
  simp

#print axioms metric_inverse
#print axioms winding_boundary1
#print axioms measured_winding_action
end AdS5CFT4.Perturbative.Narain

import AdS5CFT4.SUSY.MarginalQGTGap
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic

/-! Positivity of the actual projected tangent tensor,
including the metric-curvature bound. Derive directly
from the physical finite orthonormal coefficients and
actual finite Cauchy-Schwarz, not from a conjectured
metric on the conformal manifold. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalQGT
open Complex Real Finset
open scoped ComplexConjugate
variable {I:Type*}[Fintype I][DecidableEq I]

def metric(a:I)(x y:I→ℂ):ℝ:=(tensor a x y).re
def curvature(a:I)(x y:I→ℂ):ℝ:=2*(tensor a x y).im

lemma tensor_conj(a:I)(x y:I→ℂ):conj (tensor a x y)=tensor a y x:=by
  unfold tensor
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  simp [map_mul,mul_comm]

lemma tensor_diag(a:I)(x:I→ℂ):tensor a x x=((∑i∈univ.erase a,normSq (x i)):ℝ):=by
  unfold tensor
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm,Complex.mul_conj]

lemma metric_diag(a:I)(x:I→ℂ):metric a x x=∑i∈univ.erase a,‖x i‖^2:=by
  unfold metric
  rw [tensor_diag,Complex.ofReal_re]
  simp_rw [Complex.normSq_eq_norm_sq]

lemma metric_nonneg(a:I)(x:I→ℂ):0≤metric a x x:=by rw [metric_diag];positivity

lemma metric_symm(a:I)(x y:I→ℂ):metric a y x=metric a x y:=by
  unfold metric
  rw [←tensor_conj]
  rfl

lemma curvature_antisymm(a:I)(x y:I→ℂ):curvature a y x= -curvature a x y:=by
  unfold curvature
  rw [←tensor_conj]
  simp

theorem actual_tensor_Cauchy(a:I)(x y:I→ℂ):
    normSq (tensor a x y)≤metric a x x*metric a y y:=by
  have A:‖tensor a x y‖≤∑i∈univ.erase a,‖x i‖*‖y i‖:=by
    unfold tensor
    have Z:=norm_sum_le (univ.erase a) (fun i=>conj (x i)*y i)
    simpa only [norm_mul,Complex.norm_conj] using Z
  have B:(∑i∈univ.erase a,‖x i‖*‖y i‖)^2≤
      (∑i∈univ.erase a,‖x i‖^2)*(∑i∈univ.erase a,‖y i‖^2):=
    sum_mul_sq_le_sq_mul_sq (univ.erase a) (fun i=>‖x i‖) (fun i=>‖y i‖)
  rw [metric_diag,metric_diag,Complex.normSq_eq_norm_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) A 2).trans B

theorem actual_metric_curvature_bound(a:I)(x y:I→ℂ):
    metric a x y^2+(curvature a x y/2)^2≤metric a x x*metric a y y:=by
  have H:=actual_tensor_Cauchy a x y
  rw [Complex.normSq_apply] at H
  unfold metric curvature at *
  nlinarith

theorem actual_metric_quadratic(a:I)(x y:I→ℂ)(u v:ℝ):
    0≤u^2*metric a x x+2*u*v*metric a x y+v^2*metric a y y:=by
  have P:=metric_nonneg a (fun i=>(u:ℂ)*x i+(v:ℂ)*y i)
  have D(i:I):‖(u:ℂ)*x i+(v:ℂ)*y i‖^2=
      u^2*‖x i‖^2+2*u*v*(conj (x i)*y i).re+v^2*‖y i‖^2:=by
    rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
    unfold Complex.normSq
    simp [Complex.mul_re,Complex.mul_im]
    ring
  rw [metric_diag] at P
  simp_rw [D,Finset.sum_add_distrib,←Finset.mul_sum] at P
  rw [metric_diag,metric_diag]
  unfold metric tensor
  rw [Complex.re_sum]
  exact P

#print axioms actual_tensor_Cauchy
#print axioms actual_metric_curvature_bound
#print axioms actual_metric_quadratic
end AdS5CFT4.SUSY.MarginalQGT

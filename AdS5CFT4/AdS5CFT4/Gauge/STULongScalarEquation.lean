import AdS5CFT4.Gauge.STULongMatterMetric
import AdS5CFT4.Gauge.STULongDualField
/-! Actual constrained Cartan scalar wave equation. The warped
volume times inverse external metric is identically the 3D
metric density, so the warp derivative cancels from the
physical original scalar divergence. The original STU potential
and electric quadratic source then yield its projected 3D equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULong
open Real Finset
open scoped BigOperators
def scalar5CovDens(B:ℝ)(i:N):ℝ:=volume B*inverse B (ext i) (ext i)
theorem scalar_weight_exact(B:ℝ)(i:N):scalar5CovDens B i=η (ext i):=by
  unfold scalar5CovDens volume inverse
  have h:(ext i).val<3:=i.isLt
  simp [δ,w,h]
  rw [show exp (-(4*B))*(η (ext i)*exp (4*B))=η (ext i)*exp (-(4*B)+4*B) by rw [exp_add];ring,
    show -(4*B)+4*B=0 by ring,exp_zero,mul_one]
theorem scalar_weight_derivative(B:ℝ)(i:N):HasDerivAt (fun u=>scalar5CovDens u i) 0 B:=by
  simp_rw [scalar_weight_exact];exact hasDerivAt_const _ _
def source5Scalar(L B x:ℝ)(θ:V):ℝ:=
  volume B*(-exp (-2*x)/2*F5sq B (STULongDual.dualF (STULongDual.coupling B x) θ)
    +4/L^2*exp (-x))
theorem actual_scalarSource(L B x:ℝ)(θ:V):
    source5Scalar L B x θ=STULongDual.Y B x*STULongDual.norm θ+U0 L B x:=by
  unfold source5Scalar
  rw [mul_add,potential_weight]
  have E:=original_maxwell_weight B x (STULongDual.dualF (STULongDual.coupling B x) θ)
  have Z:STULongDual.coupling B x≠0:=(exp_pos _).ne'
  rw [STULongDual.dual_fsq Z] at E
  rw [STULongDual.reciprocal_coupling]
  field_simp [Z] at E ⊢
  linear_combination E
def project(v:V)(i:N):ℝ:=v i-(∑j:N,v j)/3
theorem actual_projectedSource(L B:ℝ)(x:V)(θ:N→V)(i:N):
    project (fun j=>source5Scalar L B (x j) (θ j)) i=
      project (fun j=>STULongDual.Y B (x j)*STULongDual.norm (θ j)+U0 L B (x j)) i:=by
  simp_rw [actual_scalarSource]
theorem projected_sum_zero(v:V):∑i:N,project v i=0:=by norm_num [project,Fin.sum_univ_three];ring
#print axioms scalar_weight_derivative
#print axioms actual_projectedSource
end AdS5CFT4.Gauge.STULong

import AdS5CFT4.Gauge.CCLPMetric
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Exact conformal rescaling of original CCLP radial/tangent metric
at y=1/r². All coefficients extend continuously to y=0; no asymptotic
inverse metric is postulated. Unit AdS radius. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLP
open Real Matrix
open scoped Topology BigOperators
def rhoBar(a b s y:ℝ):ℝ:=1+(a^2*(1-s)+b^2*s)*y
def radBar(a b m q y:ℝ):ℝ:=
    (1+a^2*y)*(1+b^2*y)*(1+y)+q^2*y^3+2*a*b*q*y^3-2*m*y^2
def tangentBar(a b m q s y:ℝ)(u v:Ang→ℝ):ℝ:=
    -dTheta a b s*(1+y)/(xi a*xi b)*u 0*v 0
    -q*dTheta a b s*y^2/(xi a*xi b*rhoBar a b s y)*(nu a b s u*v 0+nu a b s v*u 0)
    +q*y^2/rhoBar a b s y*(nu a b s u*omega a b s v+nu a b s v*omega a b s u)
    +((2*m+2*a*b*q)*y^2/rhoBar a b s y-q^2*y^3/(rhoBar a b s y)^2)*
      electricForm a b s u*electricForm a b s v
    +rhoBar a b s y/dTheta a b s*u 1*v 1
    +(1+a^2*y)/xi a*s*u 2*v 2+(1+b^2*y)/xi b*(1-s)*u 3*v 3
def metricBar(a b m q s y:ℝ):Matrix Ang Ang ℝ:=fun i j=>tangentBar a b m q s y (unit i) (unit j)
def metricTangent(a b m q x s:ℝ):Matrix Ang Ang ℝ:=fun i j=>gcomp a b m q x s i j
def boundaryDiag(a b s:ℝ):Ang→ℝ:=![-dTheta a b s/(xi a*xi b),1/dTheta a b s,s/xi a,(1-s)/xi b]
theorem actual_rescaling {a b m q r s:ℝ}(rp:0<r)(R:rho a b (r^2) s≠0):
    metricBar a b m q s (r^2)⁻¹=(r^2)⁻¹ •metricTangent a b m q (r^2) s∧
    radBar a b m q (r^2)⁻¹/rhoBar a b s (r^2)⁻¹=
      (r^2)⁻¹*deltaR a b m q r/rho a b (r^2) s:=by
  have P:r^2≠0:=pow_ne_zero _ rp.ne'
  have H:rhoBar a b s (r^2)⁻¹=rho a b (r^2) s/r^2:=by
    unfold rhoBar rho;field_simp [P];ring
  have B:rhoBar a b s (r^2)⁻¹≠0:=by rw [H];exact div_ne_zero R P
  constructor
  · ext i j
    change tangentBar a b m q s (r^2)⁻¹ (unit i) (unit j)=
      (r^2)⁻¹*tangentMetric a b m q (r^2) s (unit i) (unit j)
    unfold tangentBar tangentMetric shapeF
    rw [H]
    field_simp [P,R] <;>ring
  · unfold radBar deltaR
    rw [H]
    unfold AdS5CFT4.SUSY.IndexHorizon.radial
    field_simp [P,R] <;>ring
theorem actual_boundary_metric(a b m q s:ℝ):
    metricBar a b m q s 0=diagonal (boundaryDiag a b s):=by
  ext i j
  fin_cases i <;>fin_cases j <;>
    norm_num [metricBar,tangentBar,rhoBar,unit,boundaryDiag,diagonal_apply] <;>ring
theorem boundary_det(a b m q s:ℝ)(A:xi a≠0)(B:xi b≠0)(D:dTheta a b s≠0):
    (metricBar a b m q s 0).det= -(s*(1-s))/(xi a^2*xi b^2):=by
  rw [actual_boundary_metric,det_diagonal]
  norm_num [boundaryDiag,Fin.prod_univ_succ]
  field_simp [A,B,D]
  <;>ring
theorem metricBar_cont {a b m q s:ℝ}(A:xi a≠0)(B:xi b≠0)(D:dTheta a b s≠0):ContinuousAt (metricBar a b m q s) 0:=by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  unfold metricBar tangentBar rhoBar
  fun_prop (disch:=simp [A,B,D])
theorem metricBar_inv_cont {a b m q s:ℝ}(A:xi a≠0)(B:xi b≠0)(D:dTheta a b s≠0)(sp:0<s)(su:s<1):
    ContinuousAt (fun y:ℝ=>(metricBar a b m q s y)⁻¹) 0:=by
  have N:(metricBar a b m q s 0).det≠0:=by rw [boundary_det a b m q s A B D];exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero sp.ne' (sub_pos.mpr su).ne')) (mul_ne_zero (pow_ne_zero _ A) (pow_ne_zero _ B))
  exact (continuousAt_matrix_inv _ (show ContinuousAt Ring.inverse (metricBar a b m q s 0).det by
    rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ N)).comp (metricBar_cont A B D)
#print axioms actual_rescaling
#print axioms metricBar_inv_cont
end AdS5CFT4.Gauge.CCLP

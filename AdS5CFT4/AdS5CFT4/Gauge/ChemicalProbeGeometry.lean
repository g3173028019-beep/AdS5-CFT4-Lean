import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! Selected near-throat D3 probe in fixed neutral planar black
D3×S5, L=1; no world-volume gauge field, no radial velocity.
The brane wraps the three planar spatial axes and rotates along one
unit internal SO(2) circle. We consider trial grand Hamiltonian
H−μJ on this fixed background, not the full charged STU solution.
The usual D3 WZ electric choice r⁴−h⁴ differs by only a constant
from other gauges; it does not alter the asymptotic runaway. -/
noncomputable section
namespace AdS5CFT4.Gauge.ChemicalProbe
open Matrix Real
def lapse(h r:ℝ):ℝ:=r^2-h^4/r^2
def induced(h r v:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  diagonal ![-lapse h r+v^2,r^2,r^2,r^2]
def lag(T h r v:ℝ):ℝ:=-T*r^3*sqrt (lapse h r-v^2)+T*(r^4-h^4)
def p(T h r v:ℝ):ℝ:=T*r^3*v/sqrt (lapse h r-v^2)
def H(T h r v:ℝ):ℝ:=p T h r v*v-lag T h r v
def grand(T h r v μ:ℝ):ℝ:=H T h r v-μ*p T h r v
theorem actual_DBI_measure {h r v:ℝ}(hr:0<r)(hv:0<lapse h r-v^2):
    sqrt (-(induced h r v).det)=r^3*sqrt (lapse h r-v^2):=by
  unfold induced
  rw [det_diagonal]
  norm_num [Fin.prod_univ_succ]
  rw [show -((-lapse h r+v^2)*(r^2*(r^2*r^2)))=(r^3)^2*(lapse h r-v^2) by ring,
    sqrt_mul (sq_nonneg _),sqrt_sq (pow_nonneg hr.le _)]
theorem actual_WZ_and_DBI {T h r v:ℝ}(hr:0<r)(hv:0<lapse h r-v^2):
    -T*sqrt (-(induced h r v).det)+T*(r^4-h^4)=lag T h r v:=by
  rw [actual_DBI_measure hr hv]
  unfold lag
  ring
theorem actual_momentum {T h r v:ℝ}(hv:0<lapse h r-v^2):
    HasDerivAt (lag T h r) (p T h r v) v:=by
  have D:=(((hasDerivAt_id' v).pow 2).const_sub (lapse h r)).sqrt hv.ne'
  have K:HasDerivAt (fun w=>-T*r^3*sqrt (lapse h r-w^2)+T*(r^4-h^4)) _ v:=
    (D.const_mul (-T*r^3)).add_const _
  apply K.congr_deriv
  unfold p
  norm_num
  field_simp [(sqrt_pos.mpr hv).ne'] <;>ring

theorem actual_grand_trial(T h r μ:ℝ):
    grand T h r μ μ=T*(r^3*sqrt (lapse h r-μ^2)-r^4+h^4):=by
  unfold grand H lag
  ring
theorem actual_grand_stationary {T h r μ:ℝ}(hv:0<lapse h r-μ^2):
    HasDerivAt (fun v=>grand T h r v μ) 0 μ:=by
  have D:=(((hasDerivAt_id' μ).pow 2).const_sub (lapse h r)).sqrt hv.ne'
  have J:=(((hasDerivAt_id' μ).const_mul (T*r^3)).div D (sqrt_pos.mpr hv).ne')
  have J':HasDerivAt (p T h r) _ μ:=J
  have K:=((J'.mul (hasDerivAt_id' μ)).sub (actual_momentum (T:=T) hv)).sub (J'.const_mul μ)
  apply K.congr_deriv
  ring
/-- Actual radial derivative of the chosen exterior electric
C4 component is the fixed five-form row 4r³; horizon value zero. -/
theorem electric_WZ_gauge(h r:ℝ):
    HasDerivAt (fun r=>r^4-h^4) (4*r^3) r ∧ h^4-h^4=0:=by
  constructor
  · convert (hasDerivAt_pow 4 r).sub_const (h^4) using 1 <;>norm_num
  · ring
#print axioms electric_WZ_gauge
#print axioms actual_DBI_measure
#print axioms actual_momentum
#print axioms actual_grand_trial
#print axioms actual_grand_stationary
end AdS5CFT4.Gauge.ChemicalProbe

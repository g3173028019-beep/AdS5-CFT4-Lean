import AdS5CFT4.Gauge.BlackSingularParallel
import AdS5CFT4.Gauge.BlackSingularAffine
/-! Covariant Penrose-plane-wave profile A=−R(k,e,k,e) is the
standard geometric readout (Blau et al., hep-th/0312029).
Here the measured angular screen and affine normalization are
independent actual calculations for the AdS5 black hole.
The remaining external screen entry follows from the null Ricci
trace; the ordinary null-frame trace identity and product
curvature rule are geometric inputs, not a string crossing claim. -/
noncomputable section
namespace AdS5CFT4.Gauge.BlackSingular
open Real Set Filter
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global
open scoped Topology BigOperators
def nullRicci(μ u a b c:ℝ):ℝ:=
  sum5 (fun i=>sum5 (fun j=>roundRicci (F 1 μ) u i j*tangent a b c i*tangent a b c j))
theorem actual_null_ricci_zero {μ u a b c:ℝ}(hu:0<u)
    (hN:nullRow u (F 1 μ u) a b c=0):nullRicci μ u a b c=0:=by
  unfold nullRicci
  simp_rw [global_and_thermal_Einstein (by norm_num:0<(1:ℝ)) hu μ]
  simp [sum5,metric,tangent]
  unfold nullRow at hN
  linear_combination -4*hN

def angularA(μ J r:ℝ):ℝ:= -2*μ*J^2/r^6
def remainingA(μ J r:ℝ):ℝ:=4*μ*J^2/r^6
theorem actual_plane_wave_angular {μ u a b c J:ℝ}(hu:0<u)
    (hN:nullRow u (F 1 μ u) a b c=0)(hJ:angMom u c=J)(s t:Fin 2):
    -measuredTide μ u a b c s t=(if s=t then angularA μ J u else 0):=by
  rw [actual_nonradial_null_tide hu hN hJ]
  unfold angularA
  split_ifs <;>ring
theorem remaining_from_trace {μ u a b c J A3:ℝ}(hu:0<u)
    (hN:nullRow u (F 1 μ u) a b c=0)
    (screenTrace:2*angularA μ J u+A3= -nullRicci μ u a b c):
    A3=remainingA μ J u:=by
  rw [actual_null_ricci_zero hu hN,neg_zero] at screenTrace
  unfold angularA at screenTrace
  unfold remainingA
  linear_combination screenTrace

theorem affine_normalized_angular {μ J:ℝ}(hm:0<μ)(hj:J≠0)(E:ℝ):
    Tendsto (fun r=>affine μ E J r^2*angularA μ J r) (𝓝[>] (0:ℝ)) (𝓝 (-2/9)):=by
  have R:0<μ*J^2:=mul_pos hm (sq_pos_of_ne_zero hj)
  have L:=((actual_affine_limit hm hj E).pow 2).const_mul (-2*μ*J^2)
  have Z:(-2*μ*J^2)*(1/(3*sqrt (μ*J^2)))^2= -2/9:=by
    field_simp [(sqrt_pos.mpr R).ne']
    rw [sq_sqrt R.le]
    ring
  rw [Z] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr
  unfold angularA
  field_simp [ne_of_gt (show 0<r from hr)] <;>ring
theorem affine_normalized_remaining {μ J:ℝ}(hm:0<μ)(hj:J≠0)(E:ℝ):
    Tendsto (fun r=>affine μ E J r^2*remainingA μ J r) (𝓝[>] (0:ℝ)) (𝓝 (4/9)):=by
  have L:=(affine_normalized_angular hm hj E).const_mul (-2)
  have K:(-2:ℝ)*(-2/9)=4/9:=by norm_num
  rw [K] at L
  apply L.congr'
  filter_upwards with r
  unfold angularA remainingA
  ring
theorem radial_A_zero(μ r:ℝ):angularA μ 0 r=0 ∧ remainingA μ 0 r=0:=by simp [angularA,remainingA]
#print axioms actual_null_ricci_zero
#print axioms actual_plane_wave_angular
#print axioms remaining_from_trace
#print axioms affine_normalized_angular
#print axioms affine_normalized_remaining
end AdS5CFT4.Gauge.BlackSingular

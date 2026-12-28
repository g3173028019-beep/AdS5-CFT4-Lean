import AdS5CFT4.Gauge.FLRWAnomaly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! A de Sitter boundary is a true special case of the verified
pure AdS flat-FLRW chart, not a planar black brane at arbitrary
temperature. In its actual static coordinate patch the Euclidean
horizon is a bolt with regular period 2π/H. This intrinsic
temperature is independent of a black-hole state. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real Filter
open scoped Topology

def dSscale(H t:ℝ):ℝ:=exp (H*t)
def dSconformalTime(H t:ℝ):ℝ:= -(exp (-H*t))/H

theorem actual_dS_scale_jet(H t:ℝ):
    HasDerivAt (dSscale H) (H*dSscale H t) t:=by
  unfold dSscale
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul H).exp

theorem actual_dS_conformal_jet {H:ℝ}(hn:H≠0)(t:ℝ):
    HasDerivAt (dSconformalTime H) (1/dSscale H t) t:=by
  unfold dSconformalTime dSscale
  have D:=((((hasDerivAt_id' t).const_mul (-H)).exp).neg).div_const H
  apply D.congr_deriv
  rw [one_div,←exp_neg,show -(H*t)= -H*t by ring]
  field_simp [hn]

theorem dS_FG_warp(H t z:ℝ):
    scale (dSscale H t) (H*dSscale H t) z=
      dSscale H t*(1-H^2*z^2/4) ∧
    lapse (dSscale H t) (H*dSscale H t) (H^2*dSscale H t) z=
      1-H^2*z^2/4:=by
  have a:dSscale H t≠0:=(exp_pos _).ne'
  unfold scale c lapse
  constructor <;>field_simp [a] <;>ring

def staticF(H R:ℝ):ℝ:=1-H^2*R^2
def staticTime(H t R:ℝ):ℝ:=t-log (staticF H R)/(2*H)

theorem staticTime_R_jet {H t R:ℝ}(hn:H≠0)(hf:0<staticF H R):
    HasDerivAt (staticTime H t) (H*R/staticF H R) R:=by
  unfold staticTime
  have D:HasDerivAt (staticF H) (-2*H^2*R) R:=by
    unfold staticF
    apply ((hasDerivAt_const R (1:ℝ)).fun_sub (((hasDerivAt_id' R).pow 2).const_mul (H^2))).congr_deriv
    ring
  apply ((hasDerivAt_const R t).fun_sub ((D.log (ne_of_gt hf)).div_const (2*H))).congr_deriv
  field_simp [hn,hf.ne']
  ring

theorem actual_static_coordinate_pullback {H R:ℝ}(hf:staticF H R≠0)(dT dR spatial:ℝ):
    -(dT-H*R/staticF H R*dR)^2+
      (dR-H*R*(dT-H*R/staticF H R*dR))^2+spatial=
      -staticF H R*dT^2+dR^2/staticF H R+spatial:=by
  field_simp [hf]
  unfold staticF
  ring

def horizonRadial(H s:ℝ):ℝ:=cos (H*s)/H

theorem actual_horizon_radial_jet {H:ℝ}(hn:H≠0)(s:ℝ):
    HasDerivAt (horizonRadial H) (-sin (H*s)) s:=by
  unfold horizonRadial
  apply (((hasDerivAt_id' s).const_mul H).cos.div_const H).congr_deriv
  field_simp [hn] <;>ring

theorem exact_bolt_lapse {H:ℝ}(hn:H≠0)(s:ℝ):
    staticF H (horizonRadial H s)=sin (H*s)^2:=by
  unfold staticF horizonRadial
  field_simp [hn]
  have Q:=sin_sq_add_cos_sq (H*s)
  nlinarith only [Q]

theorem actual_proper_bolt_radius {H s:ℝ}(hn:H≠0)(hs:sin (H*s)≠0):
    deriv (horizonRadial H) s^2/staticF H (horizonRadial H s)=1:=by
  rw [(actual_horizon_radial_jet hn s).deriv,exact_bolt_lapse hn]
  field_simp [hs] <;>ring

def circumferenceRatio(H β s:ℝ):ℝ:=β*sin (H*s)/s

theorem actual_circumference_ratio_limit(H β:ℝ):
    Tendsto (circumferenceRatio H β) (𝓝[≠] 0) (𝓝 (β*H)):=by
  have A:HasDerivAt (fun t:ℝ=>β*sin (H*t)) (β*H) 0:=by
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_mul H).sin).const_mul β)
  have T:=A.tendsto_slope_zero
  change Tendsto (fun s:ℝ=>β*sin (H*s)/s) (𝓝[≠] 0) (𝓝 (β*H))
  simpa only [zero_add,mul_zero,Real.sin_zero,sub_zero,smul_eq_mul,←div_eq_inv_mul] using T

theorem actual_dS_period {H:ℝ}(hp:0<H)(β:ℝ):
    Tendsto (circumferenceRatio H β) (𝓝[≠] 0) (𝓝 (2*π)) ↔ β=2*π/H:=by
  constructor
  · intro h
    have eq:=tendsto_nhds_unique h (actual_circumference_ratio_limit H β)
    apply (eq_div_iff hp.ne').mpr
    exact eq.symm
  · intro h
    have eq:β*H=2*π:=(eq_div_iff hp.ne').mp h
    simpa [eq] using actual_circumference_ratio_limit H β

#print axioms dS_FG_warp
#print axioms actual_static_coordinate_pullback
#print axioms actual_proper_bolt_radius
#print axioms actual_dS_period
end AdS5CFT4.Gauge.FLRW

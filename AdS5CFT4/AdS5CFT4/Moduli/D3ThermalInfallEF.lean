import AdS5CFT4.Moduli.D3ThermalInfallRadius
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Actual regular ingoing EF embedding in proper time. The positive
square root of the radial discriminant is linear in τ, so the advanced
time derivative is finite all the way from rest to the horizon.
The original ambient metric normalizes the tangent, without using a
singular static time coordinate at the endpoint. -/
noncomputable section
namespace AdS5CFT4.Moduli.ThermalProbe
open Real Filter Set MeasureTheory Black.Ix
open scoped Topology Interval

def fallDroot(T L H R0 τ:ℝ):ℝ:=2*L^3*gapSlope T L H R0*τ/T
def fallVSpeed(T L H R0 τ:ℝ):ℝ:=
  areaMass T L (fallRadius T L H R0 τ)/
    (releaseE T L H R0+potentialOffset T L H (fallRadius T L H R0 τ)+fallDroot T L H R0 τ)
def fallEFTime(T L H R0 τ:ℝ):ℝ:=∫t in (0:ℝ)..τ,fallVSpeed T L H R0 t

theorem actual_discriminant_root {T L H R0 τ:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0)
    (τn:0≤τ)(τh:τ≤fallTime T L H R0):
    sqrt (radialDisc T L H R0 (fallRadius T L H R0 τ))=fallDroot T L H R0 τ:=by
  obtain ⟨lo,hi,e⟩:=fallRadius_fourth tp lp hp rr τn τh
  have k:=gapSlope_pos tp lp hp rr
  rw [exact_discriminant lp hp rr lo,e,sub_sub_cancel]
  unfold fallDroot
  apply (sqrt_eq_iff_eq_sq (mul_nonneg k.le (mul_nonneg (fallScale_pos tp lp hp rr).le (sq_nonneg τ)))
      (div_nonneg (mul_nonneg (mul_nonneg (by positivity) k.le) τn) tp.le)).mpr
  unfold fallScale
  ring

theorem EF_denom_pos {T L H R0 τ:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0)
    (τn:0≤τ)(τh:τ≤fallTime T L H R0):
    0<releaseE T L H R0+potentialOffset T L H (fallRadius T L H R0 τ)+fallDroot T L H R0 τ:=by
  have lo: H≤fallRadius T L H R0 τ:=(fallRadius_fourth tp lp hp rr τn τh).1
  have ep:0<releaseE T L H R0:=(free_between lp hp tp rr).1
  have cn:=offset_nonneg tp lp hp lo
  have dn:0≤fallDroot T L H R0 τ:=by
    unfold fallDroot
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (gapSlope_pos tp lp hp rr).le) τn) tp.le
  linarith

theorem EF_speed_cont {T L H R0 τ:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0)
    (τn:0≤τ)(τh:τ≤fallTime T L H R0):ContinuousAt (fallVSpeed T L H R0) τ:=by
  have p:=EF_denom_pos tp lp hp rr τn τh
  have a:ContinuousAt (fun t=>areaMass T L (fallRadius T L H R0 t)) τ:=by
    unfold areaMass fallRadius;fun_prop
  have b:ContinuousAt (fun t=>releaseE T L H R0+potentialOffset T L H (fallRadius T L H R0 t)+fallDroot T L H R0 t) τ:=by
    unfold potentialOffset C4 fallRadius fallDroot;fun_prop
  exact a.div b p.ne'

theorem actual_EF_time_derivative {T L H R0 τ:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0)
    (τn:0≤τ)(τh:τ≤fallTime T L H R0):
    HasDerivAt (fallEFTime T L H R0) (fallVSpeed T L H R0 τ) τ:=by
  have meas:Measurable (fallVSpeed T L H R0):=by
    unfold fallVSpeed areaMass potentialOffset C4 fallDroot fallRadius;fun_prop
  have integ:IntervalIntegrable (fallVSpeed T L H R0) volume 0 τ:=by
    apply ContinuousOn.intervalIntegrable_of_Icc τn
    intro t ht
    exact (EF_speed_cont tp lp hp rr ht.1 (ht.2.trans τh)).continuousWithinAt
  apply intervalIntegral.integral_hasDerivAt_right integ meas.stronglyMeasurable.stronglyMeasurableAtFilter
  exact EF_speed_cont tp lp hp rr τn τh

theorem rest_square_lapse {T L H R:ℝ}(lp:0<L)(hp:0<H)(hr:H≤R):
    restFactor T L H R^2=areaMass T L R^2*Black.lapse L H R:=by
  unfold restFactor areaMass
  rw [mul_pow,w_sq hp hr,factor_eq lp (hp.trans_le hr)]
  ring

def clockNorm(L H R a b:ℝ):ℝ:=Black.metric L R (Black.lapse L H R) v v*a^2+
  2*Black.metric L R (Black.lapse L H R) v r*a*b+
  Black.metric L R (Black.lapse L H R) r r*b^2

theorem actual_proper_clock {T L H R0 τ:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0)
    (τn:0≤τ)(τh:τ≤fallTime T L H R0):
    clockNorm L H (fallRadius T L H R0 τ) (deriv (fallEFTime T L H R0) τ)
      (deriv (fallRadius T L H R0) τ) = -1∧
    deriv (fallEFTime T L H R0) τ>0:=by
  let R:=fallRadius T L H R0 τ
  let B:=areaMass T L R
  let P:=releaseE T L H R0+potentialOffset T L H R
  let d:=fallDroot T L H R0 τ
  have lo:H≤R:=(fallRadius_fourth tp lp hp rr τn τh).1
  have rp:=hp.trans_le lo
  have bp:0<B:=by unfold B areaMass;positivity [rp]
  have pp:0<P+d:=EF_denom_pos tp lp hp rr τn τh
  have ds:d^2=radialDisc T L H R0 R:=by
    change fallDroot T L H R0 τ^2=radialDisc T L H R0 R
    rw [←actual_discriminant_root tp lp hp rr τn τh]
    apply sq_sqrt
    rw [exact_discriminant lp hp rr lo]
    exact mul_nonneg (gapSlope_pos tp lp hp rr).le (sub_nonneg.mpr (pow_le_pow_left₀ rp.le (fallRadius_fourth tp lp hp rr τn τh).2.1 4))
  have eq:B^2*Black.lapse L H R=P^2-d^2:=by
    rw [←rest_square_lapse lp hp lo,ds]
    unfold radialDisc P
    ring
  rw [(actual_EF_time_derivative tp lp hp rr τn τh).deriv,
      (actual_proper_radial_branch tp lp hp rr τn τh).deriv,
      actual_discriminant_root tp lp hp rr τn τh]
  change clockNorm L H R (B/(P+d)) (-d/B) = -1 ∧ B/(P+d)>0
  refine ⟨?_,div_pos bp pp⟩
  unfold clockNorm Black.metric
  field_simp [bp.ne',pp.ne']
  linear_combination (-B^2)*eq

theorem finite_horizon_crossing {T L H R0:ℝ}(tp:0<T)(lp:0<L)(hp:0<H)(rr:H<R0):
    0<fallTime T L H R0∧
    deriv (fallRadius T L H R0) (fallTime T L H R0)<0∧
    deriv (fallEFTime T L H R0) (fallTime T L H R0)>0:=by
  have time:=fallTime_pos tp lp hp rr
  refine ⟨time,?_,(actual_proper_clock tp lp hp rr time.le le_rfl).2⟩
  rw [(actual_fall_radial_derivative tp lp hp rr time.le le_rfl).deriv,(fallRadius_endpoints tp lp hp rr).2]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (fallScale_pos tp lp hp rr)) time) (by positivity)
#print axioms actual_proper_clock
#print axioms finite_horizon_crossing
end AdS5CFT4.Moduli.ThermalProbe

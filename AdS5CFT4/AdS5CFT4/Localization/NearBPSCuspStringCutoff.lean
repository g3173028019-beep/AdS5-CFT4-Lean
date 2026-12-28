import AdS5CFT4.Localization.NearBPSCuspStringAction
import AdS5CFT4.Localization.NearBPSCuspPlanarLimit
/-! Actual two-half-sheet BPS cutoff area and internal-angle
endpoint variation. Subtract the true straight-line radial
counterterm 2 sinh rho(U), not an asymptotic fitted constant.
The original theta-velocity derivative is constant 1/p, so the
selected full boundary variation is exactly 1/p before the F1
tension. This independently compares to the planar H leading term.
-/
noncomputable section
open Real Filter MeasureTheory
open scoped Topology Interval
namespace AdS5CFT4.Localization.NearBPSCusp.StringBPS
def cutArea(p U:ℝ):ℝ:=
  2*(∫u in (0:ℝ)..U,lag (rho p u) (R p u) (V p u) (thetaVel p u))-2*sinh (rho p U)
lemma cutoff_value{p:ℝ}(P:0<p)(U:ℝ):
    cutArea p U=2/p*(U-sqrt (b U)):=by
  unfold cutArea
  simp_rw [actual_lag P]
  rw [intervalIntegral.integral_const,sinh_rho]
  simp [smul_eq_mul]
  ring
lemma cutoff_rewrite{p:ℝ}(P:0<p){U:ℝ}(U0:0 ≤ U):
    cutArea p U= -2/(p*(U+sqrt (b U))):=by
  rw [cutoff_value P]
  have B:0<sqrt (b U):=by positivity [b_pos U]
  have S:=sq_sqrt (b_pos U).le
  field_simp [P.ne',show U+sqrt (b U)≠0 by positivity]
  ring_nf
  rw [S]
  unfold b
  ring
theorem bps_area_zero{p:ℝ}(P:0<p):
    Tendsto (cutArea p) atTop (𝓝 0):=by
  have H:Tendsto (fun U:ℝ↦U+sqrt (b U)) atTop atTop:=
    tendsto_atTop_mono (fun U↦le_add_of_nonneg_right (sqrt_nonneg _)) tendsto_id
  have J:Tendsto (fun U:ℝ↦(-2:ℝ)/(p*(U+sqrt (b U)))) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (H.const_mul_atTop P)
  apply J.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with U U0
  exact (cutoff_rewrite P U0).symm

/-- Actual local derivative in the theta-velocity direction,
integrated against the chosen constant normalized half-sheet
velocity variation. No global action differentiability assumption is needed. -/
def oneHalfVariation(p U:ℝ):ℝ:=
  ∫u in (0:ℝ)..U,deriv (lag (rho p u) (R p u) (V p u)) (thetaVel p u)/(2*U)
lemma variation_value{p U:ℝ}(P:0<p)(u:ℝ):
    deriv (lag (rho p u) (R p u) (V p u)) (thetaVel p u)/(2*U)=p⁻¹/(2*U):=by
  rw [(theta_jet _ _ _ _ (speed_pos P u)).deriv,exact_theta_momentum P]
theorem full_endpoint_variation{p U:ℝ}(P:0<p)(U0:0<U):
    2*oneHalfVariation p U=p⁻¹:=by
  unfold oneHalfVariation
  simp_rw [variation_value P]
  rw [intervalIntegral.integral_const]
  simp [smul_eq_mul]
  field_simp [U0.ne']
def classicalH(p lam:ℝ):ℝ:=sqrt lam/(2*π*p)
lemma factor_bps{p:ℝ}(P:0<p):factor (geometricCusp p)=p^2/(d p)^2:=by
  rw [bps_angles p |>.1,bps_angles p |>.2]
  unfold factor
  field_simp [pi_ne_zero,(d_pos p).ne']
  nlinarith [d_sq p]
lemma geometric_pos(p:ℝ):0<geometricCusp p:=by
  rw [bps_angles p |>.1,bps_angles p |>.2]
  exact div_pos pi_pos (d_pos p)
lemma geometric_lt_pi{p:ℝ}(P:0<p):|geometricCusp p|<π:=by
  rw [abs_of_pos (geometric_pos p),bps_angles p |>.1,bps_angles p |>.2]
  have H:1<d p:=by nlinarith [d_sq p,d_pos p,sq_pos_of_pos P]
  exact (div_lt_iff₀ (d_pos p)).2 (by nlinarith [mul_pos pi_pos (sub_pos.2 H)])
theorem classical_dictionary{p:ℝ}(P:0<p)(lam:ℝ):
    classicalH p lam=geometricCusp p*sqrt lam/(2*π^2*sqrt (factor (geometricCusp p))) :=by
  rw [factor_bps P,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq P.le,Real.sqrt_sq (d_pos p).le,
    bps_angles p |>.1,bps_angles p |>.2]
  unfold classicalH
  field_simp [P.ne',pi_ne_zero,(d_pos p).ne']
theorem genuine_strong_match{p:ℝ}(P:0<p):
    Tendsto (fun lam:ℝ↦planarH lam (geometricCusp p)-classicalH p lam) atTop
      (𝓝 (-3*geometricCusp p/(4*π^2*factor (geometricCusp p)))):=by
  simp_rw [classical_dictionary P]
  exact planar_strong (geometric_lt_pi P)
#print axioms full_endpoint_variation
#print axioms bps_area_zero
#print axioms genuine_strong_match
end AdS5CFT4.Localization.NearBPSCusp.StringBPS

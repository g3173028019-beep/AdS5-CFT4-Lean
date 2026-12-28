import Mathlib
/-! # H³ massive propagator on a genuine positive radial separation
For mass squared μ²−1, the radial divergence equation is
(sinh²ℓ G′)′=(μ²−1)sinh²ℓ G. The small-sphere flux is normalized
to one before summing any angular modes in H³×S¹. -/
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceGreenRadial
def G (m t:ℝ):=exp (-m*t)/(4*π*sinh t)
def dG(m t:ℝ):= -exp (-m*t)*(m*sinh t+cosh t)/(4*π*(sinh t)^2)
theorem deriv (m:ℝ){t:ℝ}(T:0<t):HasDerivAt (G m) (dG m t) t:=by
  have P:=sinh_pos_iff.mpr T
  have H:=(((hasDerivAt_id t).const_mul (-m)).exp).fun_div
    ((hasDerivAt_sinh t).const_mul (4*π)) (mul_ne_zero (by positivity) P.ne')
  unfold G dG
  convert H using 1
  · funext x;simp [neg_mul]
  · simp [neg_mul];field_simp [P.ne',pi_ne_zero];ring
def flux(m t:ℝ):= -exp (-m*t)*(m*sinh t+cosh t)/(4*π)
theorem flux_eq (m:ℝ){t:ℝ}(T:0<t):(sinh t)^2*dG m t=flux m t:=by
  unfold dG flux;field_simp [(sinh_pos_iff.mpr T).ne',pi_ne_zero]
theorem radial (m:ℝ){t:ℝ}(T:0<t):HasDerivAt (flux m) ((m^2-1)*(sinh t)^2*G m t) t:=by
  have H:=((((hasDerivAt_id t).const_mul (-m)).exp).neg.mul (((hasDerivAt_sinh t).const_mul m).add (hasDerivAt_cosh t))).div_const (4*π)
  unfold flux G
  convert H using 1
  · funext x;simp [neg_mul,Pi.add_apply,Pi.mul_apply]
  · simp [neg_mul,Pi.add_apply,Pi.neg_apply];field_simp [(sinh_pos_iff.mpr T).ne',pi_ne_zero];ring
theorem charge(m:ℝ):Tendsto (fun t:ℝ ↦ -(4*π)*(sinh t)^2*dG m t) (𝓝[>] 0) (𝓝 1):=by
  have C:Continuous (fun t:ℝ ↦ -(4*π)*flux m t):=by unfold flux;fun_prop (disch:=positivity)
  have H:Tendsto (fun t:ℝ ↦ -(4*π)*flux m t) (𝓝[>] 0) (𝓝 1):=by
    convert C.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) using 1
    unfold flux;simp;field_simp [pi_ne_zero]
  apply H.congr';filter_upwards [self_mem_nhdsWithin] with t T
  rw [←flux_eq m T];ring
-- At equal positive transverse radius r, split the physical longitudinal
-- coordinates by this Euclidean distance. In the Weyl-conformal H³ metric
-- the corresponding geodesic separation is exactly t, not a cutoff label.
def separation (r t:ℝ):=2*r*sinh (t/2)
theorem distance {r:ℝ}(R:0<r)(t:ℝ):
    1+separation r t^2/(2*r^2)=cosh t:=by
  unfold separation
  rw [show t=2*(t/2) by ring,cosh_two_mul]
  field_simp [R.ne'];linear_combination -cosh_sq_sub_sinh_sq (t/2)
theorem separated_limit(r:ℝ):Tendsto (separation r) (𝓝 0) (𝓝 0):=by
  have C:Continuous (separation r):=by unfold separation;fun_prop
  simpa [separation] using (C.continuousAt (x:=0)).tendsto
#print axioms distance
#print axioms radial
#print axioms charge
end AdS5CFT4.Localization.SurfaceGreenRadial

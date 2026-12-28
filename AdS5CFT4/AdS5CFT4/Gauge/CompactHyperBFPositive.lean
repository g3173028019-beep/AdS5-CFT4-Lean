import AdS5CFT4.Gauge.CompactHyperBFGeometry
/-! High-temperature nonnegative static radial BF form, and exact
cold negative trial. A true log-free boundary limit and finite
renormalized quadratic form are domain hypotheses, not claims
about the complete massless hyperbolic bulk spectrum. -/
noncomputable section
namespace AdS5CFT4.Gauge.CompactHyperBF
open Real Set Filter MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Localization.ReplicaBlackHole (H mass f hpos exterior factor)
theorem remainder_zero {q:ℝ}(hq:0<q)(φ:ℝ→ℝ)(a:ℝ)
    (uv:Tendsto (fun r=>r^2*φ r) atTop (𝓝 a)):
    Tendsto (fun R=>ct (mass (H q)) φ R-work (mass (H q)) φ R) atTop (𝓝 0):=by
  have A:=actual_metric_ratio_limit (mass (H q))
  have C:=continuous_sqrt.continuousAt (x:=(1:ℝ)) |>.tendsto.comp A
  have J:=((C.sub A).const_mul 2).mul (uv.pow 2)
  simp only [sqrt_one,sub_self,mul_zero,zero_mul] at J
  apply J.congr'
  filter_upwards [eventually_gt_atTop (H q)] with R hr
  exact (actual_boundary_remainder hq hr φ).symm

theorem actual_hot_positive {q:ℝ}(hq:0<q)(hle:q≤1)(φ:ℝ→ℝ)(a Q:ℝ)
    (D:∀r>0,DifferentiableAt ℝ φ r)
    (hb:∀R≥H q,IntervalIntegrable (bare (mass (H q)) φ) volume (H q) R)
    (hs:∀R≥H q,IntervalIntegrable (square (mass (H q)) φ) volume (H q) R)
    (uv:Tendsto (fun r=>r^2*φ r) atTop (𝓝 a))
    (lim:Tendsto (fun R=>action (H q) R φ) atTop (𝓝 Q)):
    0≤Q:=by
  have hm:0≤mass (H q):=(actual_q_mass_sign hq).1.mpr hle
  have E:=remainder_zero hq φ a uv
  have T:Tendsto (fun R=>∫r in H q..R,square (mass (H q)) φ r) atTop (𝓝 Q):=by
    have K:=lim.sub E
    simp only [sub_zero] at K
    apply K.congr'
    filter_upwards [eventually_ge_atTop (H q)] with R hR
    rw [finite_completion (hpos hq) hR φ D (hb R hR) (hs R hR)]
    ring
  apply ge_of_tendsto T
  filter_upwards [eventually_ge_atTop (H q)] with R hR
  apply intervalIntegral.integral_nonneg hR
  intro r hr
  have rp:0<r:=(hpos hq).trans_le hr.1
  have F:0≤f (mass (H q)) r:=by
    rcases eq_or_lt_of_le hr.1 with E|E
    · subst r;rw [factor (hpos hq)];simp
    · exact (exterior hq E).le
  unfold square
  positivity
theorem q1_trial_zero:Tendsto (fun R=>action (H 1) R trial) atTop (𝓝 0):=by
  have P:=actual_renorm_trial (hpos (by norm_num :0<(1:ℝ)))
  simpa [AdS5CFT4.Localization.ReplicaBlackHole.one] using P
#print axioms remainder_zero
#print axioms actual_hot_positive
#print axioms q1_trial_zero
end AdS5CFT4.Gauge.CompactHyperBF

import AdS5CFT4.Gauge.CompactHyperBFDynamicPhysical
/-! Boundary conditions of the finite dynamical form-norm trial.
Its fractional exterior power vanishes at a positive-temperature
horizon, the horizon work really tends to zero, and the UV
normalizable BF coefficient equals one. Integration by parts
is done only on finite regular cutoffs; the measured negative
square integral is the renormalized form after endpoint work
vanishes. No QNM or Euclidean smoothness at the bolt is inferred. -/
noncomputable section
namespace AdS5CFT4.Gauge.CompactHyperBF
open Real Filter Set MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Localization.ReplicaBlackHole (H mass f hpos factor)
theorem actual_dynamic_UV(h s:ℝ):
    Tendsto (fun r=>r^2*dynamicField h s r) atTop (𝓝 1) ∧
    Tendsto (fun r=>r^2*dynamicField h s r/log r) atTop (𝓝 0):=by
  have A:Tendsto (tvar h) atTop (𝓝 1):=by
    unfold tvar
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_pow_atTop (by decide:2≠0)).const_div_atTop (h^2))
  have P:Tendsto (fun r=>(tvar h r)^s) atTop (𝓝 1):=by
    simpa [Function.comp_def] using ((Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp A)
  have J:Tendsto (fun r=>r^2*dynamicField h s r) atTop (𝓝 1):=by
    apply P.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    unfold dynamicField trial
    field_simp [hr.ne']
  exact ⟨J,J.div_atTop tendsto_log_atTop⟩
theorem actual_horizon_value {h s:ℝ}(hh:0<h)(hs:0<s):
    Tendsto (dynamicField h s) (𝓝[>] h) (𝓝 0):=by
  have U:ContinuousAt trial h:=(actual_trial_jet hh).continuousAt
  have T:ContinuousAt (tvar h) h:=(tvar_jet h hh).continuousAt
  have Z:tvar h h=0:=by unfold tvar;field_simp [hh.ne'] <;>ring
  have P:ContinuousAt (fun r=>(tvar h r)^s) h:=T.rpow_const (Or.inr hs.le)
  have C:ContinuousAt (dynamicField h s) h:=U.mul P
  have E:dynamicField h s h=0:=by unfold dynamicField;rw [Z,zero_rpow hs.ne'];ring
  rw [←E];exact C.tendsto.mono_left nhdsWithin_le_nhds
theorem actual_horizon_work {h s:ℝ}(hh:0<h)(hs:0<s):
    Tendsto (fun r=>work (mass h) (dynamicField h s) r) (𝓝[>] h) (𝓝 0):=by
  have F:ContinuousAt (f (mass h)) h:=(AdS5CFT4.Localization.ReplicaBlackHole.f_der hh (mass h)).continuousAt
  have P: Tendsto (f (mass h)) (𝓝[>] h) (𝓝 0):=by
    have Z:f (mass h) h=0:=by rw [factor hh];ring
    rw [←Z];exact F.tendsto.mono_left nhdsWithin_le_nhds
  have A:Tendsto (fun r:ℝ=>2*r^2) (𝓝[>] h) (𝓝 (2*h^2)):=
    ((continuous_id.pow 2).const_mul 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have C:=actual_horizon_value hh hs
  unfold work AdS5CFT4.Moduli.RenyiRebuilt.radialWork
  simpa using (A.mul P).mul (C.pow 2)
theorem actual_UV_work {q:ℝ}(hq:0<q)(s:ℝ):
    Tendsto (fun R=>ct (mass (H q)) (dynamicField (H q) s) R-
      work (mass (H q)) (dynamicField (H q) s) R) atTop (𝓝 0):=
  remainder_zero hq _ 1 (actual_dynamic_UV (H q) s).1

/-- True finite physical cutoffs. The profile is smooth inside the
exterior; endpoint singular derivatives are never treated as
ordinary derivatives at r=h. -/
theorem dynamic_cutoff_identity {h a b:ℝ}(hh:0<h)(ha:h<a)(hab:a≤b)(s:ℝ)
    (I:IntervalIntegrable (bare (mass h) (dynamicField h s)) volume a b)
    (J:IntervalIntegrable (square (mass h) (dynamicField h s)) volume a b):
    (∫r in a..b,bare (mass h) (dynamicField h s) r)+ct (mass h) (dynamicField h s) b=
      (∫r in a..b,square (mass h) (dynamicField h s) r)+
      ct (mass h) (dynamicField h s) b-work (mass h) (dynamicField h s) b+
      work (mass h) (dynamicField h s) a:=by
  have E:(∫r in a..b,square (mass h) (dynamicField h s) r-bare (mass h) (dynamicField h s) r)=
      work (mass h) (dynamicField h s) b-work (mass h) (dynamicField h s) a:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (J.sub I)
    intro r hr
    rw [uIcc_of_le hab] at hr
    have ht:=ha.trans_le hr.1
    exact actual_identity (hh.trans ht) (actual_dynamic_jet hh ht s).differentiableAt
  rw [intervalIntegral.integral_sub J I] at E
  linarith
#print axioms actual_dynamic_UV
#print axioms actual_horizon_work
#print axioms actual_UV_work
#print axioms dynamic_cutoff_identity
end AdS5CFT4.Gauge.CompactHyperBF

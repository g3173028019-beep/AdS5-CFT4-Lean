import AdS5CFT4.Gauge.BFThermalMixedGround
/-! Physical BF logarithmic renormalized quadratic form:
Qκ=lim_{ε→0}[Q_bare(ε)+2fY²+Y²/log(μζ)]−κ α².
The last term imposes the mixed response convention β=κα
in the variational problem, where α is the logarithmic coefficient.
The ground-state form is nonnegative above Tc and the exact regular
critical profile is a negative trial direction below Tc. The trial
form domain permits α and β independently; the operator domain
imposes the mixed condition. No dynamical QNM eigenvalue claim. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Moduli.BFScreen
def ell(T mScale z:ℝ):ℝ:=log (mScale/(π*T)*z)
theorem ell_jet_limit {T mScale:ℝ}(Tp:0<T)(mp:0 < mScale):
    Tendsto (ell T mScale) (𝓝[>] (0:ℝ)) atBot:=by
  have A:0 < mScale/(π*T):=by positivity
  exact tendsto_log_nhdsGT_zero.comp (AdS5CFT4.Moduli.BFMixed.radial_scale_tendsto A)
theorem physical_finite_part {T mScale:ℝ}(Tp:0<T)(mp:0 < mScale):
    Tendsto (fun z=>horizonY z-logSource*ell T mScale z) (𝓝[>] (0:ℝ))
      (𝓝 (logSource*mixedRatio T mScale)):=by
  have H:=actual_horizon_BF_finite_part.sub_const (logSource*log (mScale/(π*T)))
  have E:uvFinite-logSource*log (mScale/(π*T))=logSource*mixedRatio T mScale:=by
    unfold logSource mixedRatio
    rw [log_div mp.ne' (by positivity:π*T≠0),log_div (by positivity:π*T≠0) mp.ne']
    field_simp [pi_ne_zero]
    <;>ring
  rw [E] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
  unfold ell logSource
  rw [log_mul (by positivity:mScale/(π*T)≠0) (show 0<z from hz).ne']
  ring
theorem actual_source_ratio {T mScale:ℝ}(Tp:0<T)(mp:0 < mScale):
    Tendsto (fun z=>horizonY z/ell T mScale z) (𝓝[>] (0:ℝ)) (𝓝 logSource):=by
  have T0:=(physical_finite_part Tp mp).div_atBot (ell_jet_limit Tp mp)
  have J:=T0.const_add logSource
  simp only [add_zero] at J
  apply J.congr'
  have E:∀ᶠ z:ℝ in 𝓝[>] 0,ell T mScale z<0:= (tendsto_atBot.1 (ell_jet_limit Tp mp) (-1)).mono (fun _ h=>lt_of_le_of_lt h (by norm_num))
  filter_upwards [E] with z hz
  field_simp [hz.ne]
  <;>ring
theorem physical_flux_error {T mScale:ℝ}(Tp:0<T)(mp:0 < mScale):
    Tendsto (fun z=>(horizonFlux z-logSource)*ell T mScale z) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have F:=flux_limit
  rw [actual_flux_source] at F
  have T0:=actual_canonical_flux_with_log.add ((F.sub_const logSource).mul_const (log (mScale/(π*T))))
  simp only [sub_self,zero_mul,add_zero] at T0
  apply T0.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
  unfold ell
  rw [log_mul (by positivity:mScale/(π*T)≠0) (show 0<z from hz).ne']
  ring
def logBoundary(A:Shape)(T mScale z:ℝ):ℝ:=
  (field A z)^2/ell T mScale z-groundBoundary A z
theorem actual_log_boundary_limit(A:Shape){T mScale w0:ℝ}(Tp:0<T)(mp:0 < mScale)
    (W:Tendsto A.w (𝓝[>] (0:ℝ)) (𝓝 w0)):
    Tendsto (logBoundary A T mScale) (𝓝[>] (0:ℝ)) (𝓝 ((w0*logSource)^2*mixedRatio T mScale)):=by
  have H: Tendsto (fun z=>horizonY z-horizonFlux z*ell T mScale z) (𝓝[>] (0:ℝ))
      (𝓝 (logSource*mixedRatio T mScale)):=by
    have J:=(physical_finite_part Tp mp).sub (physical_flux_error Tp mp)
    simp only [sub_zero] at J
    apply J.congr';filter_upwards with z;ring
  have K:=((W.pow 2).mul (actual_source_ratio Tp mp)).mul H
  have F:w0^2*logSource*(logSource*mixedRatio T mScale)=(w0*logSource)^2*mixedRatio T mScale:=by ring
  rw [F] at K
  apply K.congr'
  have E:∀ᶠ z:ℝ in 𝓝[>] 0,ell T mScale z<0:= (tendsto_atBot.1 (ell_jet_limit Tp mp) (-1)).mono (fun _ h=>lt_of_le_of_lt h (by norm_num))
  filter_upwards [E] with z hz
  unfold logBoundary field groundBoundary
  field_simp [hz.ne]
  <;>ring
def mixedEnergy(A:Shape)(T mScale k w0 z:ℝ):ℝ:=
  cutoff (field A) (fieldD A) z+(field A z)^2/ell T mScale z-k*(w0*logSource)^2
theorem actual_energy_lower(A:Shape){T mScale k w0 E:ℝ}(Tp:0<T)(mp:0 < mScale)
    (W:Tendsto A.w (𝓝[>] (0:ℝ)) (𝓝 w0))
    (Q:Tendsto (mixedEnergy A T mScale k w0) (𝓝[>] (0:ℝ)) (𝓝 E)):
    (w0*logSource)^2*(mixedRatio T mScale-k)≤E:=by
  have L:=(actual_log_boundary_limit A Tp mp W).sub_const (k*(w0*logSource)^2)
  have H:(w0*logSource)^2*mixedRatio T mScale-k*(w0*logSource)^2=(w0*logSource)^2*(mixedRatio T mScale-k):=by ring
  rw [H] at L
  apply le_of_tendsto_of_tendsto L Q
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
  unfold mixedEnergy logBoundary
  rw [actual_mixed_cutoff A hz]
  linarith [actual_ground_nonneg A hz]
def criticalTrial:Shape where
  w:=fun _=>1
  d:=fun _=>0
  jet:=fun z _=>hasDerivAt_const z 1
  dc:=continuousOn_const
theorem exact_trial_limit{T mScale k:ℝ}(Tp:0<T)(mp:0 < mScale):
    Tendsto (mixedEnergy criticalTrial T mScale k 1) (𝓝[>] (0:ℝ)) (𝓝 (logSource^2*(mixedRatio T mScale-k))) :=by
  have H:=actual_log_boundary_limit criticalTrial Tp mp (show Tendsto criticalTrial.w _ (𝓝 1) from tendsto_const_nhds)
  have E:=H.sub_const (k*(1*logSource)^2)
  have F:(1*logSource)^2*mixedRatio T mScale-k*(1*logSource)^2=logSource^2*(mixedRatio T mScale-k):=by ring
  rw [F] at E
  apply E.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
  unfold mixedEnergy logBoundary
  rw [actual_mixed_cutoff criticalTrial hz]
  simp [groundDensity,criticalTrial]
  <;>ring
theorem ratio_difference {T mScale k:ℝ}(Tp:0<T)(mp:0 < mScale):
    mixedRatio T mScale-k=log (T/(2*mScale*exp k/π)):=by
  unfold mixedRatio
  rw [actual_exact_finite_constant,log_div Tp.ne' (by positivity),log_div (by positivity:π*T≠0) mp.ne']
  rw [log_mul pi_ne_zero Tp.ne',log_div (by positivity) pi_ne_zero,log_mul (by positivity) (exp_pos k).ne',
    log_mul (by norm_num: (2:ℝ)≠0) mp.ne',log_exp]
  field_simp [pi_ne_zero]
  <;>ring
theorem above_critical_nonnegative(A:Shape){T mScale k w0 E:ℝ}(Tp:0<T)(mp:0 < mScale)(H:2*mScale*exp k/π≤T)
    (W:Tendsto A.w (𝓝[>] (0:ℝ)) (𝓝 w0))
    (Q:Tendsto (mixedEnergy A T mScale k w0) (𝓝[>] (0:ℝ)) (𝓝 E)):0≤E:=by
  have P:=actual_energy_lower A Tp mp W Q
  rw [ratio_difference Tp mp] at P
  exact le_trans (mul_nonneg (sq_nonneg _) (log_nonneg ((one_le_div (by positivity)).mpr H))) P
theorem below_critical_negative {T mScale k:ℝ}(Tp:0<T)(mp:0 < mScale)(H:T<2*mScale*exp k/π):
    logSource^2*(mixedRatio T mScale-k)<0:=by
  rw [ratio_difference Tp mp]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (by unfold logSource;exact neg_ne_zero.mpr (div_ne_zero (by norm_num) pi_ne_zero))) (log_neg (by positivity) ((div_lt_one (by positivity)).mpr H))
#print axioms actual_log_boundary_limit
#print axioms exact_trial_limit
#print axioms above_critical_nonnegative
#print axioms below_critical_negative
end AdS5CFT4.Gauge.MassThermal

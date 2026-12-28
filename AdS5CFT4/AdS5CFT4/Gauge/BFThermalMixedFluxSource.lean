import AdS5CFT4.Gauge.BFThermalMixedFluxBound
import Mathlib.Analysis.Calculus.LHopital
/-! Identify the independently integrated canonical flux with the
coefficient of the actual original logarithmic solution. L'Hôpital
is applied to the *reciprocals* tending to zero, not by assuming the
asymptotic expansion may be termwise differentiated. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter MeasureTheory
open scoped Topology
open AdS5CFT4.Moduli.BFScreen
def logSource:ℝ:= -(4/π)
theorem horizon_log_ratio:Tendsto (fun z=>horizonY z/log z) (𝓝[>] (0:ℝ)) (𝓝 logSource):=by
  have T:=physical_series_finite.div_atBot tendsto_log_nhdsGT_zero
  have L:=T.sub_const (4/π)
  simpa only [zero_sub,logSource] using (L.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
    field_simp [(log_neg hz.1 hz.2).ne]
    <;>ring):Tendsto (fun z=>horizonY z/log z) _ _)
theorem horizon_log_inverse:Tendsto (fun z=>log z/horizonY z) (𝓝[>] (0:ℝ)) (𝓝 logSource⁻¹):=by
  simpa only [inv_div] using horizon_log_ratio.inv₀ (by unfold logSource;exact neg_ne_zero.mpr (div_ne_zero (by norm_num) pi_ne_zero))
theorem horizonY_inv_small:Tendsto (fun z=>(horizonY z)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have L:=horizon_log_inverse.mul (tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero)
  simp only [mul_zero] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
  simp only [Function.comp_apply]
  field_simp [(log_neg hz.1 hz.2).ne]
theorem actual_derivative_flux_limit:Tendsto (fun z=>z*horizonD z) (𝓝[>] (0:ℝ)) (𝓝 limitFlux):=by
  have C:ContinuousAt (fun z:ℝ=>1-z^4) 0:=by fun_prop
  have A:Tendsto (fun z:ℝ=>1-z^4) (𝓝[>] 0) (𝓝 1):=by
    simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have H:=flux_limit.div A one_ne_zero
  simp only [div_one] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
  have N:1-z^4≠0:=sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hz.1.le hz.2 (by decide:4≠0)))
  unfold horizonFlux flux f
  simp only [Pi.div_apply]
  field_simp [N]
  <;>ring
theorem actual_flux_source:limitFlux=logSource:=by
  have D1:∀ᶠ z:ℝ in 𝓝[>] 0,HasDerivAt (fun x=>(horizonY x)⁻¹) (-horizonD z/(horizonY z)^2) z:=by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
    have Y:0<horizonY z:=gauss_series_positive (sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2.le)) (sub_lt_self _ (pow_pos hz.1 _))
    exact (horizonY_jet (horizon_interval_disk ⟨hz.1,hz.2.le⟩)).inv Y.ne'
  have D2:∀ᶠ z:ℝ in 𝓝[>] 0,HasDerivAt (fun x=>(log x)⁻¹) (-z⁻¹/(log z)^2) z:=by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
    exact (hasDerivAt_log hz.1.ne').inv (log_neg hz.1 hz.2).ne
  have N:∀ᶠ z:ℝ in 𝓝[>] 0,-z⁻¹/(log z)^2≠0:=by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
    exact div_ne_zero (neg_ne_zero.mpr (inv_ne_zero hz.1.ne')) (pow_ne_zero _ (log_neg hz.1 hz.2).ne)
  have T:=actual_derivative_flux_limit.mul (horizon_log_inverse.pow 2)
  have J:Tendsto (fun z:ℝ=> (-horizonD z/(horizonY z)^2)/(-z⁻¹/(log z)^2))
     (𝓝[>] 0) (𝓝 (limitFlux*logSource⁻¹^2)):=by
    apply T.congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
    have Y:0<horizonY z:=gauss_series_positive (sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2.le)) (sub_lt_self _ (pow_pos hz.1 _))
    field_simp [hz.1.ne',Y.ne',(log_neg hz.1 hz.2).ne]
    <;>ring
  have L:=HasDerivAt.lhopital_zero_nhdsGT D1 D2 N horizonY_inv_small
    (tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero) J
  simp only [inv_div_inv] at L
  have E:=tendsto_nhds_unique horizon_log_inverse L
  have Sn:logSource≠0:=by unfold logSource;exact neg_ne_zero.mpr (div_ne_zero (by norm_num) pi_ne_zero)
  field_simp [Sn] at E
  linarith
theorem actual_canonical_flux_with_log:
    Tendsto (fun z=>(horizonFlux z-logSource)*log z) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  simpa only [actual_flux_source] using flux_log_error
#print axioms actual_flux_source
#print axioms actual_canonical_flux_with_log
end AdS5CFT4.Gauge.MassThermal

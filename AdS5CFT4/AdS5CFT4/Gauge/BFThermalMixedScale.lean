import AdS5CFT4.Gauge.BFThermalFiniteGauss
import AdS5CFT4.Moduli.BFMixedBoundary
/-! Exact thermal critical scale in the actual BF source convention.
The same scale is compared to the independently constructed Poincare
vacuum tachyon; the opposite logarithm convention there is handled
explicitly. This is a double-trace deformation, not undeformed SYM. -/
noncomputable section
namespace AdS5CFT4.Gauge.MassThermal
open Real Set Filter MeasureTheory
open scoped Topology
open AdS5CFT4.Moduli.BFScreen
theorem actual_BF_finite_integral:
    Tendsto (fun x=>integralMode (1/2) 0 (1-x)+log x) (𝓝[>] (0:ℝ)) (𝓝 (4*log 2)):=by
  have F:Tendsto (fun x:ℝ=>2*log (1+sqrt (1+x))) (𝓝[>] 0) (𝓝 (2*log 2)):=by
    have C:ContinuousAt (fun x:ℝ=>2*log (1+sqrt (1+x))) 0:=by fun_prop (disch:=norm_num)
    have h:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    norm_num at h ⊢
    exact h
  have E:=actual_edge_limit.add F
  rw [show 2*log (2:ℝ)+2*log 2=4*log 2 by ring] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with x hx
  rw [exact_refIntegral (show 0<x from hx)]
  ring
theorem physical_series_finite:
    Tendsto (fun z=>horizonY z+4/π*log z) (𝓝[>] (0:ℝ)) (𝓝 (4*log 2/π)):=by
  have Z:Tendsto (fun z:ℝ=>z^4) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have C:ContinuousAt (fun z:ℝ=>z^4) 0:=by fun_prop
      simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
      exact (show 0<z^4 from pow_pos (show 0<z from hz) _)
  have T:=(actual_BF_finite_integral.comp Z).div_const π
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with z hz
  have t0:0≤1-z^4:=sub_nonneg.mpr (pow_le_one₀ hz.1.le hz.2.le)
  have t1:1-z^4<1:=sub_lt_self _ (pow_pos hz.1 _)
  unfold horizonY
  rw [←actual_gauss_equality t0 t1,gauss]
  have E:normBeta (1/2)=π:=by unfold normBeta;rw [show (1:ℝ)-1/2=1/2 by norm_num,Gamma_one_half_eq,←pow_two,sq_sqrt pi_pos.le]
  simp only [Function.comp_apply]
  rw [E,log_pow]
  ring
theorem actual_exact_finite_constant:uvFinite=4*log 2/π:=
  tendsto_nhds_unique (l:=𝓝[>] (0:ℝ)) actual_horizon_BF_finite_part physical_series_finite
theorem thermal_critical_scale {T mScale k:ℝ}(Tp:0<T)(mp:0 < mScale):
    mixedRatio T mScale=k ↔ T=2*mScale*exp k/π:=by
  rw [mixed_ratio_unique_temperature Tp mp,actual_exact_finite_constant]
  have E:k+π*(4*log 2/π)/4=k+log 2:=by field_simp [pi_ne_zero] <;>ring
  rw [E,exp_add,exp_log (by norm_num:0<(2:ℝ))]
  congr 1
  ring
#print axioms actual_exact_finite_constant
#print axioms thermal_critical_scale
end AdS5CFT4.Gauge.MassThermal

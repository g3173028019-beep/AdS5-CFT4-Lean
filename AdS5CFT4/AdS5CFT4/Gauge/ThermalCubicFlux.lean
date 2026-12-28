import AdS5CFT4.Gauge.ThermalCubicIntegral
import Mathlib.Analysis.Calculus.LHopital
/-! Independent compact-x form of the actual regular BF source
flux, required for the mixed quadratic stationary variation.
Use the already verified Gauss equation, integrate the original
flux, then identify its limit by actual reciprocal L'Hôpital. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalCubic
open Real Set Filter MeasureTheory
open scoped Interval Topology
open AdS5CFT4.Gauge.MassThermal
def gD(x:ℝ):ℝ:= -gaussPrime (1/2) (1-x)
def gDD(x:ℝ):ℝ:=gaussSecond (1/2) (1-x)
def gFlux(x:ℝ):ℝ:=x*(1-x)*gD x
def fluxLimit:ℝ:= -(∫x in (0:ℝ)..1,g x)/4

theorem g_jet {x:ℝ}(hx:0<x):HasDerivAt g (gD x) x:=by
  have H:1-x<1:=by linarith
  have J:HasDerivAt (gauss (1/2)) (gaussPrime (1/2) (1-x)) (1-x):=
    gauss_jet (by norm_num) (by norm_num) H
  have K:=J.comp x ((hasDerivAt_id' x).const_sub 1)
  change HasDerivAt g _ x at K
  apply K.congr_deriv
  unfold gD
  ring
theorem gD_jet {x:ℝ}(hx:0<x):HasDerivAt gD (gDD x) x:=by
  have H:1-x<1:=by linarith
  have J:HasDerivAt (gaussPrime (1/2)) (gaussSecond (1/2) (1-x)) (1-x):=
    gauss_prime_jet (by norm_num) (by norm_num) H
  have K:=(J.comp x ((hasDerivAt_id' x).const_sub 1)).neg
  change HasDerivAt gD _ x at K
  apply K.congr_deriv
  unfold gDD
  ring
theorem actual_gflux_jet {x:ℝ}(hx:0<x):HasDerivAt gFlux (g x/4) x:=by
  have H:=actual_gauss_ode (show 0<(1/2:ℝ) by norm_num) (by norm_num) (show 1-x<1 by linarith)
  have J:=(((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1))).mul (gD_jet hx)
  apply J.congr_deriv
  simp only [g,gD,gDD,Pi.mul_apply,id_eq,mul_one,one_mul]
  unfold eulerOp at H
  linear_combination H

theorem gauss_integrable:IntervalIntegrable g volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,integrableOn_Ioc_iff_integrableOn_Ioo]
  have I:IntervalIntegrable (fun x:ℝ=>x^(-(1/12):ℝ)) volume 0 1:=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have J:IntegrableOn (fun x:ℝ=>(22/π)*x^(-(1/12):ℝ)) (Ioo 0 1):=
    (I.1.mono_set Ioo_subset_Ioc_self).const_mul _
  have C:ContinuousOn g (Ioo (0:ℝ) 1):=fun x hx=>(g_jet hx.1).continuousAt.continuousWithinAt
  apply J.mono' (C.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_of_nonneg (actual_gauss_positive hx).le]
  exact actual_gauss_bound hx
theorem actual_flux_formula {x:ℝ}(hx:x∈Ioo (0:ℝ) 1):
    gFlux x= -(∫t in x..1,g t)/4:=by
  have C:ContinuousOn gFlux (Icc x 1):=fun t ht=>(actual_gflux_jet (hx.1.trans_le ht.1)).continuousAt.continuousWithinAt
  have I:IntervalIntegrable g volume x 1:=gauss_integrable.mono_set (by
    rw [uIcc_of_le hx.2.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left hx.1.le)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2.le C
    (fun t ht=>actual_gflux_jet (hx.1.trans ht.1)) (I.div_const 4)
  rw [intervalIntegral.integral_div] at H
  have Z:gFlux 1=0:=by simp [gFlux]
  rw [Z] at H
  linarith

theorem actual_flux_limit:Tendsto gFlux (𝓝[>] (0:ℝ)) (𝓝 fluxLimit):=by
  have I:IntegrableOn g (uIcc (0:ℝ) 1):=by
    rw [uIcc_of_le zero_le_one,integrableOn_Icc_iff_integrableOn_Ioc];exact gauss_integrable.1
  have C:ContinuousOn (fun t=>∫x in t..1,g x) (Icc (0:ℝ) 1):=by
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval_left I
  have D:𝓝[>] (0:ℝ)≤𝓝[Icc (0:ℝ) 1] (0:ℝ):=by
    rw [←nhdsWithin_Ioo_eq_nhdsGT (show (0:ℝ)<1 by norm_num)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have L:=((C 0 ⟨le_rfl,zero_le_one⟩).tendsto.mono_left D).neg.div_const 4
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  exact (actual_flux_formula ht).symm

theorem genuine_log_ratio:Tendsto (fun x=>g x/log x) (𝓝[>] (0:ℝ)) (𝓝 (-1/π)):=by
  have A:=actual_BF_normalized_log.neg
  have B:Tendsto (fun x=> -(profile (1/2) x/(x^(1/2:ℝ)*(-log x)))) (𝓝[>] (0:ℝ)) (𝓝 (-1/π)):=by
    simpa only [neg_div] using A
  apply B.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
  unfold profile g
  have Z:x^(1/2:ℝ)≠0:=(rpow_pos_of_pos hx.1 _).ne'
  field_simp [Z,(log_neg hx.1 hx.2).ne]
theorem genuine_log_inverse:Tendsto (fun x=>log x/g x) (𝓝[>] (0:ℝ)) (𝓝 ((-1/π:ℝ)⁻¹)):=by
  simpa only [inv_div] using genuine_log_ratio.inv₀ (div_ne_zero (by norm_num) pi_ne_zero)
theorem g_inv_small:Tendsto (fun x=>(g x)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have L:=genuine_log_inverse.mul (tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero)
  simp only [mul_zero] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
  simp only [Function.comp_apply]
  field_simp [(log_neg hx.1 hx.2).ne,(actual_gauss_positive hx).ne']
theorem derivative_flux_limit:Tendsto (fun x=>x*gD x) (𝓝[>] (0:ℝ)) (𝓝 fluxLimit):=by
  have M:Tendsto (fun x:ℝ=>1-x) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    have C:ContinuousAt (fun x:ℝ=>1-x) 0:=by fun_prop
    simpa using C.tendsto.mono_left nhdsWithin_le_nhds
  have L:=actual_flux_limit.div M one_ne_zero
  simp only [div_one] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
  unfold gFlux
  simp only [Pi.div_apply]
  field_simp [sub_ne_zero.mpr hx.2.ne']
theorem actual_flux_coefficient:fluxLimit= -1/π:=by
  have D1:∀ᶠ x:ℝ in 𝓝[>] 0,HasDerivAt (fun x=>(g x)⁻¹) (-gD x/(g x)^2) x:=by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
    exact (g_jet hx.1).inv (actual_gauss_positive hx).ne'
  have D2:∀ᶠ x:ℝ in 𝓝[>] 0,HasDerivAt (fun x=>(log x)⁻¹) (-x⁻¹/(log x)^2) x:=by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
    exact (hasDerivAt_log hx.1.ne').inv (log_neg hx.1 hx.2).ne
  have N:∀ᶠ x:ℝ in 𝓝[>] 0,-x⁻¹/(log x)^2≠0:=by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
    exact div_ne_zero (neg_ne_zero.mpr (inv_ne_zero hx.1.ne')) (pow_ne_zero _ (log_neg hx.1 hx.2).ne)
  have T:=derivative_flux_limit.mul (genuine_log_inverse.pow 2)
  have J:Tendsto (fun x:ℝ=>(-gD x/(g x)^2)/(-x⁻¹/(log x)^2)) (𝓝[>] 0)
      (𝓝 (fluxLimit*((-1/π:ℝ)⁻¹)^2)):=by
    apply T.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x hx
    field_simp [hx.1.ne',(actual_gauss_positive hx).ne',(log_neg hx.1 hx.2).ne] <;>ring
  have L:=HasDerivAt.lhopital_zero_nhdsGT D1 D2 N g_inv_small
    (tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero) J
  simp only [inv_div_inv] at L
  have E:=tendsto_nhds_unique genuine_log_inverse L
  field_simp [pi_ne_zero] at E ⊢
  linarith [E]
#print axioms actual_gflux_jet
#print axioms actual_flux_formula
#print axioms actual_flux_coefficient
end AdS5CFT4.Gauge.ThermalCubic

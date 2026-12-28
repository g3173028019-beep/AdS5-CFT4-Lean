import AdS5CFT4.Moduli.SpatialWilsonGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! A true long spatial Wilson strip exists in the classical
connected branch: the width is logarithmically unbounded as
its maximal depth reaches the horizon. The genuine area
remainder is uniformly integrable after the standard straight
rim subtraction. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialWilson
open Real Filter Set MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Localization ThermalString

theorem spatial_black_upper{t:ℝ}(ht:t∈Ioo (0:ℝ) 1):black t≤4*(1-t):=by
  unfold black
  have H:1-t^4=(1-t)*(1+t+t^2+t^3):=by ring
  rw [H]
  have h2:=pow_le_one₀ ht.1.le ht.2.le (n:=2)
  have h3:=pow_le_one₀ ht.1.le ht.2.le (n:=3)
  calc _≤(1-t)*4:=mul_le_mul_of_nonneg_left (show 1+t+t^2+t^3≤4 by linarith [ht.2,h2,h3]) (sub_nonneg.mpr ht.2.le)
       _=_:=mul_comm _ _
theorem spatial_collar_density{Z t:ℝ}(hZ:Z∈Ioo (0:ℝ) 1)(ht:t∈Icc (1/2:ℝ) Z):
    (1/32:ℝ)/(1-t)≤slope Z t:=by
  have T:t∈Ioo (0:ℝ) 1:=⟨by linarith [ht.1],ht.2.trans_lt hZ.2⟩
  have A:0<black t:=VacuumStripMath.turnPositive T
  have B:=interior_scaled (Ioo_subset_Icc_self hZ) T
  have C:black (Z*t)≤2*black t:=by
    have D:t^4≤1:=pow_le_one₀ T.1.le T.2.le
    have ZT:t*t≤Z*t:=mul_le_mul_of_nonneg_right ht.2 T.1.le
    have P:=pow_le_pow_left₀ (mul_nonneg T.1.le T.1.le) ZT 4
    unfold black at *
    nlinarith only [P,sq_nonneg (1-t^4)]
  have K:sqrt (black t)*sqrt (black (Z*t))≤2*black t:=by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow,sq_sqrt A.le,sq_sqrt B.le]
    nlinarith only [mul_le_mul_of_nonneg_left C A.le,sq_nonneg (black t)]
  have M:sqrt (black t)*sqrt (black (Z*t))≤8*(1-t):=by linarith [spatial_black_upper T]
  have t2:(1:ℝ)/4≤t^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (show 0≤t+1/2 by linarith [ht.1])]
  unfold slope VacuumStripMath.turnSlope
  change (1/32:ℝ)/(1-t)≤t^2/sqrt (black t)/sqrt (black (Z*t))
  rw [show t^2/sqrt (black t)/sqrt (black (Z*t))=t^2/(sqrt (black t)*sqrt (black (Z*t))) by ring]
  apply (div_le_div_iff₀ (sub_pos.mpr T.2) (mul_pos (sqrt_pos.mpr A) (sqrt_pos.mpr B))).mpr
  nlinarith only [M,mul_le_mul_of_nonneg_right t2 (sub_nonneg.mpr T.2.le)]

theorem spatial_log_width{Z:ℝ}(hZ:Z∈Ioo (0:ℝ) 1)(hhalf:1/2≤Z):
    log ((1/2:ℝ)/(1-Z))/32≤width Z:=by
  have p:0<1-Z:=sub_pos.mpr hZ.2
  have I:IntervalIntegrable (slope Z) volume 0 1:=(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (spatial_slope_integrable hZ)
  have J:IntervalIntegrable (fun t:ℝ=>(1/32:ℝ)/(1-t)) volume (1/2) Z:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hhalf]
    apply continuousOn_const.div (continuousOn_const.sub continuous_id.continuousOn)
    intro t ht;have T:t<1:=ht.2.trans_lt hZ.2;change 1-t≠0;linarith
  have M:=intervalIntegral.integral_mono_on (μ:=volume) hhalf J (I.mono_set (by
    rw [uIcc_of_le hhalf,uIcc_of_le zero_le_one];exact Icc_subset_Icc (by norm_num) hZ.2.le)) (fun t ht=>spatial_collar_density hZ ht)
  have K:=intervalIntegral.integral_mono_interval (by norm_num:0≤(1/2:ℝ)) hhalf hZ.2.le
    (show 0≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] slope Z from Eventually.of_forall fun _=>spatial_slope_nonneg) I
  have E:∫t in (1/2:ℝ)..Z,(1/32:ℝ)/(1-t)=log ((1/2:ℝ)/(1-Z))/32:=by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (f:=fun x:ℝ=>x⁻¹) (d:=1),
      integral_inv_of_pos p (by norm_num)]
    rw [show 1-1*(2:ℝ)⁻¹=1/2 by norm_num,show (1/2:ℝ)/(1-Z)=1*2⁻¹*(1-Z)⁻¹ by ring]
    ring
  have b:0≤∫t in (0:ℝ)..1,slope Z t:=intervalIntegral.integral_nonneg zero_le_one (fun _ _=>spatial_slope_nonneg)
  have W:∫t in (0:ℝ)..1,slope Z t≤width Z:=by
    unfold width
    rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at b ⊢
    nlinarith only [mul_nonneg (show 0≤2*Z-1 by linarith) b]
  rw [E] at M
  exact (M.trans K).trans W

theorem spatial_width_diverges:Tendsto width (𝓝[<] (1:ℝ)) atTop:=by
  have H:Tendsto (fun Z:ℝ=>1-Z) (𝓝[<] 1) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have C:ContinuousAt (fun Z:ℝ=>1-Z) 1:=by fun_prop
      have D:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1))
      simpa using D
    · filter_upwards [self_mem_nhdsWithin] with Z hZ
      exact sub_pos.mpr (show Z<1 from hZ)
  have L:=tendsto_log_nhdsGT_zero.comp H
  have N:Tendsto (fun Z:ℝ=>-log (1-Z)) (𝓝[<] 1) atTop:=tendsto_neg_atTop_iff.mpr L
  have V:=((tendsto_atTop_add_const_left _ (log (1/2:ℝ)) N).atTop_div_const (by norm_num:(0:ℝ)<32))
  apply tendsto_atTop_mono' _ _ V
  filter_upwards [Ioo_mem_nhdsLT (show (1/2:ℝ)<1 by norm_num)] with Z hZ
  have Z0:Z∈Ioo (0:ℝ) 1:=⟨by linarith [hZ.1],hZ.2⟩
  change (log (1/2:ℝ)+ -log (1-Z))/32≤width Z
  rw [←sub_eq_add_neg,←log_div (by norm_num: (1/2:ℝ)≠0) (sub_pos.mpr hZ.2).ne']
  exact spatial_log_width Z0 hZ.1.le

#print axioms spatial_collar_density
#print axioms spatial_width_diverges
end AdS5CFT4.Moduli.SpatialWilson

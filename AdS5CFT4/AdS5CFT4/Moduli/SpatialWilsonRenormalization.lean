import AdS5CFT4.Moduli.SpatialWilsonGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Independent UV subtraction of the genuine spatial Wilson
worldsheet. Uniform remainder survives after the limit in which
the UV cutoff is removed first, before the turning point goes
to the thermal horizon. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialWilson
open Real Filter Set MeasureTheory
open scoped Topology Interval
open AdS5CFT4.Localization ThermalString

def corr(Z t:ℝ):ℝ:=(remRatio Z t-1)/t^2
def ren(Z:ℝ):ℝ:=width Z/Z^2+2*((∫ t in Ioo (0:ℝ) 1,corr Z t)-1)/Z
def cut(Z e:ℝ):ℝ:=2*(Z*(∫ t in e..1,gram5 (Z*t) longTangent (QuarkPotential.branchTangent (slope Z t)))-1/(Z*e))

theorem remRatio_bounds{Z t:ℝ}(hZ:Z∈Ioo (0:ℝ) 1)(ht:t∈Ioo (0:ℝ) 1):
    black t≤remRatio Z t ∧ remRatio Z t≤1:=by
  have A:0<black t:=VacuumStripMath.turnPositive ht
  have B:=interior_scaled (Ioo_subset_Icc_self hZ) ht
  have C:black t≤black (Z*t):=by
    unfold black
    apply sub_le_sub_left
    exact pow_le_pow_left₀ (mul_nonneg hZ.1.le ht.1.le) (by nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr hZ.2.le)]) 4
  have A1:black t≤1:=by unfold black;exact sub_le_self _ (pow_nonneg ht.1.le _)
  have B1:black (Z*t)≤1:=by unfold black;exact sub_le_self _ (pow_nonneg (mul_nonneg hZ.1.le ht.1.le) _)
  have A2:black t≤sqrt (black t):=by
    apply (sq_le_sq₀ A.le (sqrt_nonneg _)).mp
    rw [sq_sqrt A.le]
    nlinarith only [mul_nonneg A.le (sub_nonneg.mpr A1)]
  have B2:sqrt (black (Z*t))≤1:=by simpa using sqrt_le_sqrt B1
  unfold remRatio
  constructor
  · apply (le_div_iff₀ (sqrt_pos.mpr B)).mpr
    exact (mul_le_of_le_one_right A.le B2).trans A2
  · exact (div_le_one (sqrt_pos.mpr B)).mpr (sqrt_le_sqrt C)
theorem corr_bound{Z t:ℝ}(hZ:Z∈Ioo (0:ℝ) 1)(ht:t∈Ioo (0:ℝ) 1):
    -1≤corr Z t ∧ corr Z t≤0:=by
  have R:=remRatio_bounds hZ ht
  have t4:t^4≤t^2:=by nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2.le (n:=2)))]
  unfold corr
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos ht.1)).mpr
    unfold black at R
    linarith [R.1,t4]
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr R.2) (sq_nonneg _)
theorem corr_integrable{Z:ℝ}(hZ:Z∈Ioo (0:ℝ) 1):IntegrableOn (corr Z) (Ioo 0 1):=by
  have I:IntegrableOn (fun _ :ℝ=>(1:ℝ)) (Ioo 0 1):=integrableOn_const (by simp)
  apply I.mono'
  · unfold corr remRatio black
    apply Measurable.aestronglyMeasurable;fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    have B:=corr_bound hZ ht
    rw [Real.norm_eq_abs,abs_of_nonpos B.2]
    linarith

theorem corr_integral_bound{Z:ℝ}(hZ:Z∈Ioo (0:ℝ) 1):
    -1≤(∫t in Ioo (0:ℝ) 1,corr Z t) ∧ (∫t in Ioo (0:ℝ) 1,corr Z t)≤0:=by
  have I:=corr_integrable hZ
  have K:IntegrableOn (fun _ :ℝ=>(-1:ℝ)) (Ioo 0 1):=integrableOn_const (by simp)
  have L:=integral_mono_ae K I (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht;exact (corr_bound hZ ht).1)
  have R:(∫t in Ioo (0:ℝ) 1,corr Z t)≤0:=integral_nonpos_of_ae (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht;exact (corr_bound hZ ht).2)
  exact ⟨by simpa using L,R⟩

theorem actual_cut_split{Z e:ℝ}(hZ:Z∈Ioo (0:ℝ) 1)(he:e∈Ioo (0:ℝ) 1):
    cut Z e=2*((∫t in e..1,slope Z t)+(∫t in e..1,corr Z t)-1)/Z:=by
  have I:IntervalIntegrable (slope Z) volume e 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le he.2.le]
    exact (spatial_slope_integrable hZ).mono_set (Ioo_subset_Ioo he.1.le le_rfl)
  have C:IntervalIntegrable (corr Z) volume e 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le he.2.le]
    exact (corr_integrable hZ).mono_set (Ioo_subset_Ioo he.1.le le_rfl)
  have invI:IntervalIntegrable (fun t:ℝ=>1/t^2) volume e 1:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le he.2.le]
    exact continuousOn_const.div (continuous_id.pow 2).continuousOn (fun t ht=>pow_ne_zero 2 (he.1.trans_le ht.1).ne')
  have J:(∫t in e..1,1/t^2)=1/e-1:=by
    have D(t:ℝ)(ht:t∈Ioo e 1):HasDerivAt (fun x:ℝ=> -1/x) (1/t^2) t:=by
      convert (hasDerivAt_const t (-1:ℝ)).fun_div (hasDerivAt_id' t) (he.1.trans ht.1).ne' using 1 <;>ring
    have S:ContinuousOn (fun x:ℝ=>-1/x) (Icc e 1):=continuousOn_const.div continuousOn_id (fun t ht=>(he.1.trans_le ht.1).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he.2.le S D invI];ring
  have E:(∫ t in e..1,gram5 (Z*t) longTangent (QuarkPotential.branchTangent (slope Z t)))=
      ∫t in e..1,(1/Z^2)*(slope Z t+corr Z t+1/t^2):=by
    apply intervalIntegral.integral_congr_Ioo_of_le he.2.le
    intro t ht
    have T:t∈Ioo (0:ℝ) 1:=⟨he.1.trans ht.1,ht.2⟩
    have ZT:Z*t∈Ioo (0:ℝ) 1:=⟨mul_pos hZ.1 T.1,(show Z*t≤t by nlinarith [mul_nonneg T.1.le (sub_nonneg.mpr hZ.2.le)]).trans_lt T.2⟩
    change gram5 (Z*t) longTangent (QuarkPotential.branchTangent (slope Z t))=(1/Z^2)*(slope Z t+corr Z t+1/t^2)
    rw [actual_spatial_area ZT,actual_area_split hZ T]
    unfold corr
    field_simp [hZ.1.ne',T.1.ne'] <;>ring
  unfold cut
  rw [E,intervalIntegral.integral_const_mul,intervalIntegral.integral_add (I.add C) invI,intervalIntegral.integral_add I C,J]
  field_simp [hZ.1.ne',he.1.ne'] <;>ring

theorem integral_left_limit{g:ℝ→ℝ}(I:IntegrableOn g (Ioo (0:ℝ) 1)):
    Tendsto (fun e=>∫t in e..1,g t) (𝓝[>] 0) (𝓝 (∫t in Ioo (0:ℝ) 1,g t)):=by
  have ci:IntegrableOn g (uIcc (0:ℝ) 1):=by
    rw [uIcc_of_le zero_le_one,integrableOn_Icc_iff_integrableOn_Ioo];exact I
  have h:=intervalIntegral.continuousOn_primitive_interval_left ci
  have h0:0∈uIcc (0:ℝ) 1:=left_mem_uIcc
  have T:ContinuousWithinAt (fun e=>∫t in e..1,g t) (Icc (0:ℝ) 1) 0:=by simpa [uIcc_of_le zero_le_one] using h 0 h0
  have L:=T.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝[Icc (0:ℝ) 1] 0 from by
    apply nhdsWithin_le_iff.mpr
    filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with t ht
    exact ⟨ht.1.le,ht.2.le⟩)
  rwa [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at L

theorem actual_cut_renormalizes{Z:ℝ}(hZ:Z∈Ioo (0:ℝ) 1):
    Tendsto (cut Z) (𝓝[>] 0) (𝓝 (ren Z)):=by
  have L:=((((integral_left_limit (spatial_slope_integrable hZ)).add (integral_left_limit (corr_integrable hZ))).sub_const 1).const_mul 2).div_const Z
  have e:2*((∫t in Ioo (0:ℝ) 1,slope Z t)+(∫t in Ioo (0:ℝ) 1,corr Z t)-1)/Z=ren Z:=by unfold ren width;field_simp [hZ.1.ne'] <;>ring
  rw [e] at L
  apply L.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with t ht
  exact (actual_cut_split hZ ht).symm

#print axioms actual_cut_renormalizes
end AdS5CFT4.Moduli.SpatialWilson

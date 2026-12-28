import AdS5CFT4.Gauge.StripVacuumMIbound
/-! Quantitative pure AdS5 strip depth bound from a true elementary
integral comparison. C≤2/3 (the actual C is smaller), which is
enough for a direct geometric causal-wedge inclusion proof. -/
noncomputable section
namespace AdS5CFT4.Gauge.StripVacuum
open Real Set MeasureTheory Filter
open scoped Interval Topology
def auxCube(t:ℝ):ℝ:=t^3/sqrt (1-t^2)
theorem cube_aux_relation {t:ℝ}(h:t∈Ioo (0:ℝ) 1):auxCube t=t^2*auxSlope t:=by
  unfold auxCube auxSlope
  ring
theorem slope_le_cube {t:ℝ}(h:t∈Ioo (0:ℝ) 1):slope t≤auxCube t:=by
  have A:t^4≤1:=by simpa using pow_le_pow_left₀ h.1.le h.2.le 4
  have B:t^6≤t^2:=by nlinarith [mul_le_mul_of_nonneg_left A (sq_nonneg t)]
  have C:t^2<1:=by simpa using pow_lt_pow_left₀ h.2 h.1.le (by decide:2≠0)
  unfold slope auxCube
  exact div_le_div_of_nonneg_left (pow_nonneg h.1.le _) (sqrt_pos.mpr (sub_pos.mpr C)) (sqrt_le_sqrt (sub_le_sub_left B _))
theorem cube_integrable:IntervalIntegrable auxCube volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),integrableOn_Ioc_iff_integrableOn_Ioo]
  have I:IntegrableOn auxSlope (Ioo (0:ℝ) 1):=aux_interval.1.mono_set Ioo_subset_Ioc_self
  have M:Measurable auxCube:=by unfold auxCube;fun_prop
  apply I.mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  rw [cube_aux_relation ht,Real.norm_of_nonneg (mul_nonneg (sq_nonneg t) (aux_positive ht).le)]
  exact mul_le_of_le_one_left (aux_positive ht).le
    (by simpa using pow_le_pow_left₀ ht.1.le ht.2.le 2)
def cubePrimitive(t:ℝ):ℝ:= -sqrt (1-t^2)+(sqrt (1-t^2))^3/3
theorem cube_primitive_jet {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):
    HasDerivAt cubePrimitive (auxCube t) t:=by
  have P:t^2<1:=by simpa using pow_lt_pow_left₀ ht.2 ht.1.le (by decide:2≠0)
  have A:=((hasDerivAt_pow 2 t).const_sub 1).sqrt (sub_pos.mpr P).ne'
  unfold cubePrimitive auxCube
  apply (A.neg.fun_add ((A.pow 3).div_const 3)).congr_deriv
  try simp only [Pi.pow_apply]
  field_simp [(sqrt_pos.mpr (sub_pos.mpr P)).ne']
  ring_nf
  rw [sq_sqrt (sub_nonneg.mpr P.le)]
  ring
theorem cube_integral:(∫t in (0:ℝ)..1,auxCube t)=2/3:=by
  have C:Continuous cubePrimitive:=by unfold cubePrimitive;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) C.continuousOn
    (fun t ht=>cube_primitive_jet ht) cube_integrable]
  norm_num [cubePrimitive]
theorem width_at_most_two_thirds:widthConst≤2/3:=by
  rw [←cube_integral]
  unfold widthConst
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) slope_interval cube_integrable (fun t ht=>slope_le_cube ht)
theorem tail_upper {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):tail t≤widthConst:=by
  have A:IntervalIntegrable slope volume 0 t:=slope_interval.mono_set (by
    rw [uIcc_of_le ht.1.le,uIcc_of_le (by norm_num:(0:ℝ)≤1)]
    exact Icc_subset_Icc_right ht.2.le)
  have B:IntervalIntegrable slope volume t 1:=slope_interval.mono_set (by
    rw [uIcc_of_le ht.2.le,uIcc_of_le (by norm_num:(0:ℝ)≤1)]
    exact Icc_subset_Icc_left ht.1.le)
  have P:0≤∫u in (0:ℝ)..t,slope u:=by
    rw [intervalIntegral.integral_of_le ht.1.le,integral_Ioc_eq_integral_Ioo]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
    exact (slope_pos ⟨hu.1,hu.2.trans ht.2⟩).le
  have E:=intervalIntegral.integral_add_adjacent_intervals A B
  unfold tail widthConst
  linarith
theorem tail_nonneg {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):0≤tail t:=by
  unfold tail
  rw [intervalIntegral.integral_of_le ht.2.le,integral_Ioc_eq_integral_Ioo]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with u hu
  exact (slope_pos ⟨ht.1.trans hu.1,hu.2⟩).le
#print axioms width_at_most_two_thirds
end AdS5CFT4.Gauge.StripVacuum

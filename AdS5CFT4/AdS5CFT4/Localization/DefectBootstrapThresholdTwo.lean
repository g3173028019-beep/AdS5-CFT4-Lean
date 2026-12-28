import AdS5CFT4.Localization.DefectBootstrapThreshold
/-! The second actual integrated long block has at most a simple pole
at the unitarity bound. The first has the already verified double
pole. This distinction is needed in the physical weak-coupling
lowest-state squeeze; a fixed-x limit would not suffice. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.DefectBootstrap

theorem second_scaled_bound{a:ℝ}(A:1<a)(B:a≤2):
    0≤(a-1)^2*I2 a ∧ (a-1)^2*I2 a≤8*(a-1):=by
  have d:0<a-1:=by linarith
  refine ⟨mul_nonneg (sq_nonneg _) (I2_positive A).le,?_⟩
  have Q:Integrable (fun x:ℝ=>x^(a-1)) μ:=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (show (0:ℝ)<1/2 by norm_num)).mpr (by linarith)
  have C: I2 a≤8/(a-1)*∫x,x^(a-1) ∂μ :=by
    rw [I2,←integral_const_mul]
    apply integral_mono_ae (K2_int A) (Q.const_mul _)
    filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
    have E:=K2_envelope A X.1 X.2
    rw [abs_of_pos (K2_pos A X.1 X.2)] at E
    exact E.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (H_half_uniform A B) d.le)
      (rpow_nonneg X.1.le _))
  rw [base_power (by linarith:0<a)] at C
  have E: (1/2:ℝ)^a/a≤1:=by
    apply (div_le_one (by linarith:0<a)).2
    exact (rpow_le_one (by norm_num) (by norm_num) (by linarith:0≤a)).trans (by linarith)
  have T:=C.trans (mul_le_of_le_one_right (by positivity:0≤8/(a-1)) E)
  have P:=mul_le_mul_of_nonneg_left T (sq_nonneg (a-1))
  calc
    _≤_:=P
    _=_:=by field_simp [d.ne'] <;>ring

theorem actual_second_scaled_threshold:
    Tendsto (fun a:ℝ=>(a-1)^2*I2 a) (𝓝[>] 1) (𝓝 0):=by
  have T: Tendsto (fun a:ℝ=>8*(a-1)) (𝓝[>] 1) (𝓝 0):=by
    have C:Continuous (fun a:ℝ=>8*(a-1)):=continuous_const.mul (continuous_id.sub continuous_const)
    simpa using (C.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
  apply squeeze_zero' _ _ T
  · filter_upwards [Ioo_mem_nhdsGT (show (1:ℝ)<2 by norm_num)] with a A
    exact (second_scaled_bound A.1 A.2.le).1
  · filter_upwards [Ioo_mem_nhdsGT (show (1:ℝ)<2 by norm_num)] with a A
    exact (second_scaled_bound A.1 A.2.le).2

#print axioms actual_second_scaled_threshold
end AdS5CFT4.Localization.DefectBootstrap

import AdS5CFT4.Localization.SphereYMHeatNormalize
import AdS5CFT4.Localization.CartanCameronMartin
import AdS5CFT4.Localization.SphereYMFluxTraceAnalytic
import AdS5CFT4.Localization.SphereYMFluxFourierActual
/-! # Actual complex measured source under compact heat rescaling
The same ordinary Weyl partition normalization is retained for every
bounded Fourier insertion. Only the actual Lebesgue/Gaussian change of
measure is used, without a contour translation in eigenvalue space. -/
noncomputable section
open Real Complex MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace AdS5CFT4.Localization.SphereYMHeat
theorem weyl_integral_complex {N : ℕ} (f : cartan N→ℂ) :
    (∫x,f x ∂weylMeasure N)=∫x,(weylWeight x:ℂ)*f x ∂gaussianCartan N := by
  rw [weylMeasure,integral_withDensity_eq_integral_toReal_smul (f:=fun x : cartan N ↦ ENNReal.ofReal (weylWeight x)) (ENNReal.measurable_ofReal.comp original_weight_meas)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (show 0≤weylWeight _ from sq_nonneg _),Complex.real_smul]
theorem gaussian_integral_complex {N : ℕ} (f : cartan N→ℂ) :
    (∫x,f x ∂gaussianCartan N)=∫x,(CartanCameronMartin.den x:ℂ)*f x := by
  rw [CartanCameronMartin.density,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (CartanCameronMartin.nn _),Complex.real_smul]
theorem density_match {N : ℕ} (x : cartan N) :
    volumeFactor^N*CartanCameronMartin.den x*weylWeight x=heatKernel unitTime 0 0 x := by
  unfold CartanCameronMartin.den heatKernel weylWeight volumeFactor unitTime
  simp only [Pi.zero_apply,add_zero,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,div_one]
  rw [Finset.prod_mul_distrib,prod_const,Finset.card_univ,Fintype.card_fin,←mul_assoc,←mul_pow]
  have H : Real.sqrt (2*π)≠0 := by positivity
  rw [mul_inv_cancel₀ H,one_pow,one_mul,pow_two]
  have E : (∏ i : Fin N, Real.exp (-(x i)^2/2))=(∏ i : Fin N,Real.exp (-(1/2)*(x i)^2)) := by
    apply prod_congr rfl;intro i _;congr 1;ring
  rw [E];ring
theorem unit_measure_complex {N : ℕ} (f : cartan N→ℂ) :
    (∫x,(heatKernel unitTime 0 0 x:ℂ)*f x) =
      (volumeFactor^N:ℝ)*(∫x,f x ∂weylMeasure N) := by
  rw [weyl_integral_complex,gaussian_integral_complex,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [←density_match]
  push_cast;ring
def heatSource {N : ℕ} (A : ℝ) (f : cartan N→ℂ) : ℂ :=
  ∫x,(heatKernel A 0 0 x:ℂ)*f x
theorem exact_heat_source {N : ℕ} {A : ℝ} (H : 0<A) (f : cartan N→ℂ) :
    heatSource A f=(zeroPrefactor N A:ℂ)*
      (∫x,f ((heatScale A)⁻¹ • x) ∂weylMeasure N) := by
  let d := heatScale A
  have D : 0<d := heatScale_pos H
  have S : d^2=2*A := heatScale_sq H
  have T : A*d⁻¹^2=unitTime := by rw [inv_pow,S];unfold unitTime;field_simp <;> ring
  let F := fun x : cartan N ↦ (heatKernel A 0 0 x:ℂ)*f x
  have V := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (cartan N)) F D.le
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at V
  unfold F at V
  simp_rw [dilation_point D T,smul_zero,Complex.ofReal_mul,mul_assoc,integral_const_mul,Complex.real_smul] at V
  rw [unit_measure_complex] at V
  unfold heatSource zeroPrefactor
  change _=(↑(d⁻¹^(2*degSum N)*volumeFactor^N/d^N):ℂ)*
    (∫x,f (d⁻¹ • x) ∂weylMeasure N)
  push_cast at V ⊢
  rw [div_mul_eq_mul_div]
  have d0 : (d:ℂ)≠0 := by exact_mod_cast D.ne'
  apply (eq_div_iff (pow_ne_zero N d0)).2
  linear_combination -V
#print axioms exact_heat_source
end AdS5CFT4.Localization.SphereYMHeat

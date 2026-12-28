import AdS5CFT4.Gauge.TensorZeroOpticalGap
/-! Exact finite zero-frequency extension of the scalar damping
quotient. A genuine integral in the auxiliary unit interval gives
uniform norm control including q=0; no spurious 1/q singularity. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open scoped Topology
def gapQuotient (q:ℂ) (a:ℝ):ℂ:=if q=0 then (a:ℂ) else (1-Complex.exp (-(2*q*(a:ℂ))))/(2*q)
theorem gapQuotient_integral (q:ℂ) (a:ℝ):
    gapQuotient q a=(a:ℂ)*∫x in (0:ℝ)..1,Complex.exp (-(2*q*(a:ℂ)*(x:ℂ))) :=by
  by_cases z:q=0
  · subst q;simp [gapQuotient]
  by_cases e:a=0
  · subst a;simp [gapQuotient,z]
  have v:(2*q*(a:ℂ))≠0:=mul_ne_zero (mul_ne_zero (by norm_num) z) (ofReal_ne_zero.mpr e)
  have D (t:ℝ):HasDerivAt (fun x:ℝ=>Complex.exp (-(2*q*(a:ℂ)*(x:ℂ)))/(-(2*q*(a:ℂ))))
      (Complex.exp (-(2*q*(a:ℂ)*(t:ℂ)))) t:=by
    have X:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 t:=(hasDerivAt_id' t).ofReal_comp
    apply ((((X.const_mul (2*q*(a:ℂ))).neg).cexp).div_const (-(2*q*(a:ℂ)))).congr_deriv
    simp only [Pi.neg_apply]
    field_simp [v] <;>ring
  have C:IntervalIntegrable (fun x:ℝ=>Complex.exp (-(2*q*(a:ℂ)*(x:ℂ)))) volume 0 1:=by
    apply Continuous.intervalIntegrable;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>D t) C]
  unfold gapQuotient;rw [if_neg z];simp only [ofReal_one,ofReal_zero,mul_one,mul_zero,neg_zero,Complex.exp_zero]
  field_simp [z,ofReal_ne_zero.mpr e] <;>ring
theorem gapQuotient_norm {q:ℂ} (hq:0≤q.re) {a:ℝ} (ha:0≤a):‖gapQuotient q a‖≤a:=by
  rw [gapQuotient_integral,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  have D:‖∫x in (0:ℝ)..1,Complex.exp (-(2*q*(a:ℂ)*(x:ℂ)))‖≤1:=by
    have A:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1) (C:=1)
      (f:=fun x:ℝ=>Complex.exp (-(2*q*(a:ℂ)*(x:ℂ)))) (fun x hx=>by
      rw [uIoc_of_le zero_le_one] at hx
      have E:Complex.exp (-(2*q*(a:ℂ)*(x:ℂ)))=dampExponent q (2*a*x):=by unfold dampExponent;congr 1;push_cast;ring
      rw [E];exact closed_damp_norm hq (by positivity [hx.1.le]))
    simpa using A
  exact mul_le_of_le_one_right ha D
theorem gapQuotient_error {q:ℂ} (hq:0≤q.re) {a:ℝ} (ha:0≤a):
    ‖gapQuotient q a-(a:ℂ)‖≤min (2*a) (2*a^2*‖q‖):=by
  apply le_min
  · rw [show 2*a=a+a by ring]
    exact (norm_sub_le _ _).trans (add_le_add (gapQuotient_norm hq ha) (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]))
  · have C:IntervalIntegrable (fun x:ℝ=>Complex.exp (-(2*q*(a:ℂ)*(x:ℂ)))) volume 0 1:=by
      apply Continuous.intervalIntegrable;fun_prop
    have E:gapQuotient q a-(a:ℂ)=(a:ℂ)*∫x in (0:ℝ)..1,(Complex.exp (-(2*q*(a:ℂ)*(x:ℂ)))-1):=by
      rw [gapQuotient_integral,intervalIntegral.integral_sub C intervalIntegrable_const,intervalIntegral.integral_const]
      simp;ring
    rw [E,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    have M:‖∫x in (0:ℝ)..1,(Complex.exp (-(2*q*(a:ℂ)*(x:ℂ)))-1)‖≤2*a*‖q‖:=by
      have A:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1) (C:=2*a*‖q‖)
        (f:=fun x:ℝ=>Complex.exp (-(2*q*(a:ℂ)*(x:ℂ)))-1) (fun x hx=>by
        rw [uIoc_of_le zero_le_one] at hx
        have E:Complex.exp (-(2*q*(a:ℂ)*(x:ℂ)))=dampExponent q (2*a*x):=by unfold dampExponent;congr 1;push_cast;ring
        have Z:dampExponent 0 (2*a*x)=1:=by simp [dampExponent]
        rw [E,←Z]
        refine (damp_boundary_Lipschitz hq (by simp) (by positivity [hx.1.le])).trans ?_
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hx.2) (norm_nonneg _))
      simpa using A
    exact (mul_le_mul_of_nonneg_left M ha).trans_eq (by ring)
#print axioms gapQuotient_integral
#print axioms gapQuotient_error
end AdS5CFT4.Gauge.TensorMomentum.Static

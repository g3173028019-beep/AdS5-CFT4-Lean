import AdS5CFT4.Moduli.LLMOneForm
import AdS5CFT4.Moduli.LLMPoissonMass
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Absolute planar integrability of the LLM connection kernel, even
for an unbounded boundary color distribution. The radial envelope
is controlled by an honest integrable Cauchy function. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real Set MeasureTheory
def kernelEnv(y t:ℝ):ℝ:=t/(π*(t^2+y^2)^2)
theorem env_int {y:ℝ}(hy:0<y):Integrable (fun p:ℂ↦kernelEnv y ‖p‖):=by
  apply (integrable_fun_norm_addHaar (volume:Measure ℂ)).mpr
  simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,smul_eq_mul]
  have tame:Integrable (fun t:ℝ↦(1/(π*y^2))*(1+(y⁻¹*t)^2)⁻¹):=(integrable_inv_one_add_mul_sq (inv_ne_zero hy.ne')).const_mul _
  have c:Continuous (fun t:ℝ↦t*kernelEnv y t):=by unfold kernelEnv;fun_prop (disch:=exact fun x↦mul_ne_zero pi_ne_zero (pow_ne_zero _ (by positivity:x^2+y^2≠0)))
  apply tame.integrableOn.mono' c.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  change 0<t at ht
  have p:0<t^2+y^2:=by positivity
  have q: 1+(y⁻¹*t)^2=(t^2+y^2)/y^2:=by field_simp;ring
  rw [kernelEnv,Real.norm_eq_abs,abs_of_nonneg (by positivity),q]
  field_simp;nlinarith only [sq_nonneg y]
theorem connection_kernels {y:ℝ}(hy:0<y):
    Integrable (fun p:ℂ↦VX p.re p.im y) ∧ Integrable (fun p:ℂ↦VY p.re p.im y) :=by
  have ex:=env_int hy
  have f:Continuous (fun p:ℂ↦VX p.re p.im y):=by
    unfold VX den;fun_prop (disch:=exact fun w↦mul_ne_zero pi_ne_zero (pow_ne_zero _ (by positivity:w.re^2+w.im^2+y^2≠0)))
  have g:Continuous (fun p:ℂ↦VY p.re p.im y):=by
    unfold VY den;fun_prop (disch:=exact fun w↦mul_ne_zero pi_ne_zero (pow_ne_zero _ (by positivity:w.re^2+w.im^2+y^2≠0)))
  have d(p:ℂ):den p.re p.im y=‖p‖^2+y^2:=by rw [Complex.sq_norm,Complex.normSq_apply];unfold den;ring
  constructor
  · apply ex.mono' f.aestronglyMeasurable;filter_upwards with p
    rw [VX,kernelEnv,d,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by positivity:0<π*(‖p‖^2+y^2)^2)]
    exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm p) (by positivity)
  · apply ex.mono' g.aestronglyMeasurable;filter_upwards with p
    rw [VY,kernelEnv,d,Real.norm_eq_abs,abs_div,abs_of_pos (by positivity:0<π*(‖p‖^2+y^2)^2)]
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm p) (by positivity)
#print axioms connection_kernels
end AdS5CFT4.Moduli.LLM

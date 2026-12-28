import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
/-! # A causal half-line kernel, not an assumed dispersion sum
The damped sine-over-frequency kernel is computed by differentiation
under a dominated integral and the exact complex Laplace transform.
The frequency regulator is exponential; its time kernel is arctan. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral.Causal
open Real Filter Set MeasureTheory
open scoped Topology
def damp (a x:ℝ):=exp (-a*x)
def sineK (a t x:ℝ):=damp a x*sin (t*x)/x
def cosK (a t x:ℝ):=damp a x*cos (t*x)
abbrev μ:=volume.restrict (Ioi (0:ℝ))
theorem damp_int {a:ℝ} (h:0<a):Integrable (damp a) μ:=integrableOn_exp_mul_Ioi (neg_neg_of_pos h) 0
theorem bound_sine {a t x:ℝ} (p:0<x):‖sineK a t x‖≤|t| *damp a x:=by
  unfold sineK damp;rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (exp_pos _),abs_of_pos p]
  apply (div_le_iff₀ p).mpr
  have h:=Real.abs_sin_le_abs (x:=t*x);rw [abs_mul,abs_of_pos p] at h
  calc _≤damp a x*(|t| *x):=mul_le_mul_of_nonneg_left h (exp_pos _).le
       _=_:=by unfold damp;ring
theorem cos_integral {a:ℝ} (h:0<a) (t:ℝ):(∫x,cosK a t x ∂μ)=a/(a^2+t^2):=by
  let z:ℂ:=⟨-a,t⟩
  have e:z.re<0:=neg_lt_zero.mpr h
  have i:=integrableOn_exp_mul_complex_Ioi e 0
  have pt (x:ℝ):cosK a t x=(Complex.exp (z*(x:ℂ))).re:=by simp [cosK,damp,Complex.exp_re,Complex.mul_re,Complex.mul_im,z]
  simp_rw [pt];change (∫x in Ioi (0:ℝ),RCLike.re (Complex.exp (z*(x:ℂ))))=_
  rw [integral_re i,integral_exp_mul_complex_Ioi e]
  simp [z,Complex.div_re,Complex.normSq_apply,pow_two,div_eq_mul_inv]
theorem sine_int {a:ℝ} (h:0<a) (t:ℝ):Integrable (sineK a t) μ:=by
  have m:Measurable (sineK a t):=by unfold sineK damp;fun_prop
  apply ((damp_int h).const_mul |t|).mono' m.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;exact bound_sine hx
theorem sine_d {a:ℝ} (h:0<a) (t:ℝ):HasDerivAt (fun s=>∫x,sineK a s x ∂μ) (a/(a^2+t^2)) t:=by
  rw [←cos_integral h]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=sineK a) (F':=cosK a) (s:=univ) (by simp)
    (Eventually.of_forall fun s=>(sine_int h s).aestronglyMeasurable) (sine_int h t) (by unfold cosK damp;fun_prop) _ (damp_int h) _).2
  · filter_upwards with x;intro s _
    unfold cosK damp;rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)];exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;intro s _
    have x0:0<x:=hx
    apply (((((hasDerivAt_id s).mul_const x).sin).const_mul (damp a x)).div_const x).congr_deriv
    unfold cosK;dsimp;field_simp [x0.ne'] <;>ring
theorem damped_sine {a:ℝ} (h:0<a) (t:ℝ):(∫x,sineK a t x ∂μ)=arctan (t/a):=by
  let F:=fun s:ℝ=>(∫x,sineK a s x ∂μ)-arctan (s/a)
  have d (s:ℝ):HasDerivAt F 0 s:=by
    have g:=(hasDerivAt_arctan (s/a)).comp s ((hasDerivAt_id s).div_const a)
    apply ((sine_d h s).sub g).congr_deriv
    field_simp [h.ne',show a^2+s^2≠0 by positivity,show 1+(s/a)^2≠0 by positivity] <;>ring
  have c:F t=F 0:=is_const_of_deriv_eq_zero (fun s=>(d s).differentiableAt) (fun s=>(d s).deriv) t 0
  have z:F 0=0:=by simp [F,sineK]
  exact sub_eq_zero.mp (c.trans z)
#print axioms cos_integral
#print axioms damped_sine
end AdS5CFT4.Gauge.ShearSpectral.Causal

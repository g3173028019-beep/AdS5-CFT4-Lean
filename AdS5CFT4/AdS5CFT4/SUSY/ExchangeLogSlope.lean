import AdS5CFT4.SUSY.LightconeStringContacts
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform imaginary-frequency control after subtracting protected exchange
The difference quotient of (1+h)^(-z) at h=e^{-t} tends to −z.
A real-interval derivative estimate gives norm ≤|z| independently of
t and without an exponential cost in Im z. This is the key uniform
subtraction of the protected U pole before taking a logarithmic limit. -/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.ExchangeLC
open Schwinger Lightcone BetaContour

def f (z:ℂ)(h:ℝ):=powc (1+h) (-z)
def oneEnd (z:ℂ)(t:ℝ):=powc (sigmoid t) z
def slopeEnd (z:ℂ)(t:ℝ):=(exp t:ℂ)*(oneEnd z t-1)
def remain (z:ℂ)(t:ℝ):=slopeEnd z t+((2:ℂ)+(exp (-t):ℂ))*oneEnd z t
def density (z:ℂ)(R t:ℝ):=remain z t*oneEnd z (R-t)

theorem f_zero (z:ℂ):f z 0=1:=by simp [f,powc]
theorem sample (z:ℂ)(t:ℝ):oneEnd z t=f z (exp (-t)):=by
  unfold oneEnd f powc;rw [sigmoid_def,log_inv];push_cast;congr 1;ring
theorem derived (z:ℂ){h:ℝ}(H:0<1+h):HasDerivAt (f z) (f z h*((1+h:ℝ)⁻¹:ℂ)*(-z)) h:=by
  have D:=((((hasDerivAt_id h).const_add 1).log H.ne').ofReal_comp.mul_const (-z)).cexp
  unfold f powc;simpa [one_div,mul_assoc,Function.comp_def] using D

theorem flat (z:ℂ)(d:0≤z.re){h:ℝ}(p:0≤h):‖f z h‖≤1:=by
  unfold f;rw [pc_norm _ _ (by linarith),Complex.neg_re]
  exact rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr d)

theorem lipschitz (z:ℂ)(d:0≤z.re){h:ℝ}(p:0≤h):‖f z h-1‖≤‖z‖*h:=by
  have B (t:ℝ)(s:t∈Ico (0:ℝ) h):‖f z t*((1+t:ℝ)⁻¹:ℂ)*(-z)‖≤‖z‖:=by
    have T:0<1+t:=by linarith only [s.1]
    rw [norm_mul,norm_mul,norm_neg,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos T]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (flat z d s.1) (inv_nonneg.mpr T.le) (inv_le_one_of_one_le₀ (by linarith only [s.1])))
  have H:=norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=h)
    (fun t q↦(derived z (by linarith only [q.1])).hasDerivWithinAt) B h (right_mem_Icc.mpr p)
  simpa only [f_zero,sub_zero] using H

theorem slope_bound (z:ℂ)(d:0≤z.re)(t:ℝ):‖slopeEnd z t‖≤‖z‖:=by
  unfold slopeEnd;rw [sample,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  calc _≤exp t*(‖z‖*exp (-t)):=mul_le_mul_of_nonneg_left (lipschitz z d (exp_pos _).le) (exp_pos _).le
       _=‖z‖:=by rw [exp_neg];field_simp [(exp_pos t).ne']

theorem slope_limit (z:ℂ):Tendsto (slopeEnd z) atTop (𝓝 (-z)):=by
  have H:HasDerivAt (f z) (-z) 0:=by simpa [f_zero] using derived z (h:=0) (by norm_num)
  have e:Tendsto (fun t:ℝ↦exp (-t)) atTop (𝓝[>] 0):=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_atBot.comp tendsto_neg_atTop_atBot,Eventually.of_forall (fun t↦exp_pos _)⟩
  apply (H.tendsto_slope_zero_right.comp e).congr';filter_upwards with t
  unfold slopeEnd;rw [sample]
  change (exp (-t))⁻¹ • (f z (0+exp (-t))-f z 0)=_
  rw [zero_add,f_zero,exp_neg,inv_inv,Complex.real_smul]

theorem one_norm (z:ℂ)(t:ℝ):‖oneEnd z t‖=(sigmoid t)^z.re:=pc_norm _ _ (sigmoid_pos _)
theorem one_le (z:ℂ)(d:0≤z.re)(t:ℝ):‖oneEnd z t‖≤1:=by rw [one_norm];exact rpow_le_one (sigmoid_nonneg _) (sigmoid_le_one _) d
theorem one_exp (z:ℂ)(d:0≤z.re)(t:ℝ):‖oneEnd z t‖≤exp (t*z.re):=by
  rw [one_norm,exp_mul];exact rpow_le_rpow (sigmoid_nonneg _) (sexp _) d

theorem one_lim (z:ℂ):Tendsto (oneEnd z) atTop (𝓝 1):=by
  unfold oneEnd powc;simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_sigmoid_atTop.log one_ne_zero)).mul_const z)

theorem remain_cont (z:ℂ):Continuous (remain z):=by
  have h:Continuous (oneEnd z):=Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_sigmoid.log (fun x↦(sigmoid_pos x).ne'))).mul_const _)
  unfold remain slopeEnd;exact ((Complex.continuous_ofReal.comp Real.continuous_exp).mul (h.sub continuous_const)).add
    ((continuous_const.add (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg))).mul h)

theorem remain_lim (z:ℂ):Tendsto (remain z) atTop (𝓝 (2-z)):=by
  have h:Tendsto (fun t:ℝ↦(exp (-t):ℂ)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  unfold remain
  simpa only [remain,add_zero,mul_one,sub_eq_add_neg,add_comm (-z)] using
    (slope_limit z).add ((h.const_add 2).mul (one_lim z))

#print axioms slope_bound
#print axioms remain_lim
end AdS5CFT4.SUSY.ExchangeLC

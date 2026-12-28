import AdS5CFT4.Gauge.ROpticalImages
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.PSeries

/-! # Every thermal image has zero real optical sum
Compute the complex Laplace first moment on the real half-line. Its
value is purely imaginary. The absolute-integral majorant is exactly
1/(n+1)², so the subsequent interchange is legitimate including t→0. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics.Source
open Complex Filter Set MeasureTheory
open scoped Topology

def freq (n:ℕ):ℝ:=n+1
def B (n:ℕ):ℂ:=(-1+I)*(freq n:ℂ)
private theorem positive (n:ℕ):0<freq n:=by unfold freq;positivity
private theorem Bn (n:ℕ):B n≠0:=by
  apply mul_ne_zero _ (ofReal_ne_zero.mpr (positive n).ne');intro h;have e:=congrArg Complex.im h;norm_num at e
theorem image_eq (n:ℕ) (t:ℝ):image n t=(t:ℂ)*Complex.exp (B n*(t:ℂ)):=by
  unfold image ray B freq;rw [←Complex.exp_natCast_mul];push_cast;congr 2;ring
theorem image_norm (n:ℕ) {t:ℝ} (h:0≤t):‖image n t‖=t*Real.exp (-freq n*t):=by
  rw [image_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h,Complex.norm_exp]
  unfold B;simp [Complex.mul_re,Complex.mul_im]
theorem abs_integral (n:ℕ):(∫t:ℝ in Ioi 0,‖image n t‖)=1/(freq n)^2:=by
  have E:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=freq n) (by norm_num) (positive n)
  have G:Real.Gamma 2=1:=by simpa using Real.Gamma_nat_eq_factorial 1
  rw [setIntegral_congr_fun measurableSet_Ioi (g:=fun t:ℝ=>t*Real.exp (-freq n*t)) (fun t h=>image_norm n h.le)]
  norm_num only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one] at E
  simpa [G,Real.rpow_two,neg_mul,one_div] using E
theorem image_integrable (n:ℕ):IntegrableOn (image n) (Ioi 0):=by
  have s:Continuous (image n):=by unfold image ray;fun_prop
  exact (integrable_norm_iff s.aestronglyMeasurable).mp (Integrable.of_integral_ne_zero
    (by rw [abs_integral];exact div_ne_zero one_ne_zero (pow_ne_zero _ (positive n).ne')))

private def expMode (n:ℕ) (t:ℝ):=Complex.exp (B n*(t:ℂ))
private def anti (n:ℕ) (t:ℝ):=(image n t)/B n-expMode n t/(B n)^2
private theorem mode_der (n:ℕ) (t:ℝ):HasDerivAt (expMode n) (expMode n t*B n) t:=by
  have ID:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 t:=(hasDerivAt_id' t).ofReal_comp
  apply (ID.const_mul (B n)).cexp.congr_deriv;unfold expMode;ring
private theorem anti_der (n:ℕ) (t:ℝ):HasDerivAt (anti n) (image n t) t:=by
  have ID:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 t:=(hasDerivAt_id' t).ofReal_comp
  have e:=mode_der n t
  have E:image n=(fun t:ℝ=>(t:ℂ)*expMode n t):=funext (image_eq n)
  have D:HasDerivAt (image n) (1*expMode n t+(t:ℂ)*(expMode n t*B n)) t:=by rw [E];exact ID.mul e
  apply ((D.div_const (B n)).sub (e.div_const ((B n)^2))).congr_deriv
  rw [E];field_simp [Bn n];ring

theorem exact_image_integral (n:ℕ):(∫t:ℝ in Ioi 0,image n t)=I/(2*(freq n:ℂ)^2):=by
  have v:=positive n
  have E:Tendsto (expMode n) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have d:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (freq n) v
    simpa [expMode,Complex.norm_exp,B,mul_re,mul_im] using d
  have R:Tendsto (image n) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have d:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (freq n) v
    simp only [Real.rpow_one] at d;apply d.congr';filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht;exact (image_norm n ht).symm
  have L:Tendsto (anti n) atTop (𝓝 0):=by
    change Tendsto (fun t=>image n t / B n-expMode n t/(B n)^2) _ _
    have l:=(R.div_const (B n)).sub (E.div_const ((B n)^2)); simpa only [sub_zero,zero_div] using l
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _=>anti_der n t) (image_integrable n) L]
  simp only [anti,image,ofReal_zero,zero_mul,zero_div,expMode,mul_zero,Complex.exp_zero,zero_sub,sub_neg_eq_add,zero_add]
  rw [div_eq_div_iff (pow_ne_zero _ (Bn n)) (mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.mpr v.ne')))]
  unfold B;ring_nf;simp [I_sq,Complex.I_pow_three]

theorem sum_abs_integrals:Summable (fun n=>∫t:ℝ in Ioi 0,‖image n t‖):=by
  simp_rw [abs_integral]
  have h:=((Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)).comp_injective Nat.succ_injective
  simpa [freq,Function.comp_def] using h
#print axioms exact_image_integral
#print axioms sum_abs_integrals
end AdS5CFT4.Gauge.ROptics.Source

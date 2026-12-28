import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.PSeries
import Mathlib.Tactic
/-! Genuine complex Laplace first moment on the positive half-line.
The earlier optical image computation used one fixed complex ray;
the thermal boost spectral kernel requires arbitrary Re(a)>0.
The norm integral and primitive are checked for that full domain. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Complex Filter Set MeasureTheory
open scoped Topology
def expMode(a:ℂ)(p:ℝ):ℂ:=Complex.exp (-a*(p:ℂ))
def laplaceMode(a:ℂ)(p:ℝ):ℂ:=(p:ℂ)*expMode a p
def laplacePrimitive(a:ℂ)(p:ℝ):ℂ:=laplaceMode a p/(-a)-expMode a p/a^2
theorem laplace_norm (a:ℂ){p:ℝ}(hp:0≤p):
    ‖laplaceMode a p‖=p*Real.exp (-a.re*p):=by
  rw [laplaceMode,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp,expMode,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]
theorem absolute_laplace {a:ℂ}(A:0<a.re):(∫p in Ioi (0:ℝ),‖laplaceMode a p‖)=1/a.re^2:=by
  rw [setIntegral_congr_fun measurableSet_Ioi (g:=fun p:ℝ=>p*Real.exp (-a.re*p)) (fun p hp=>laplace_norm a hp.le)]
  have E:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=a.re) (by norm_num) A
  have G:Real.Gamma 2=1:=by simpa using Real.Gamma_nat_eq_factorial 1
  norm_num only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one] at E
  simpa [G,Real.rpow_two,neg_mul,one_div] using E
theorem laplace_integrable {a:ℂ}(A:0<a.re):IntegrableOn (laplaceMode a) (Ioi 0):=by
  have C:Continuous (laplaceMode a):=by unfold laplaceMode expMode;fun_prop
  exact (integrable_norm_iff C.aestronglyMeasurable).mp (Integrable.of_integral_ne_zero
    (by rw [absolute_laplace A];positivity))
theorem mode_jet (a:ℂ)(p:ℝ):HasDerivAt (expMode a) (expMode a p*(-a)) p:=by
  have ID:HasDerivAt (fun p:ℝ=>(p:ℂ)) 1 p:=(hasDerivAt_id' p).ofReal_comp
  apply (ID.const_mul (-a)).cexp.congr_deriv
  unfold expMode;ring
theorem primitive_jet {a:ℂ}(A:a≠0)(p:ℝ):HasDerivAt (laplacePrimitive a) (laplaceMode a p) p:=by
  have ID:HasDerivAt (fun p:ℝ=>(p:ℂ)) 1 p:=(hasDerivAt_id' p).ofReal_comp
  have H:=ID.mul (mode_jet a p)
  unfold laplacePrimitive
  apply ((H.div_const (-a)).sub ((mode_jet a p).div_const (a^2))).congr_deriv
  unfold laplaceMode
  field_simp [A];ring
theorem exact_laplace {a:ℂ}(A:0<a.re):(∫p in Ioi (0:ℝ),laplaceMode a p)=1/a^2:=by
  have Az:a≠0:=by intro h;rw [h,Complex.zero_re] at A;linarith
  have E:Tendsto (expMode a) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have H:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 a.re A
    simpa [expMode,Complex.norm_exp,Complex.mul_re,Complex.mul_im] using H
  have R:Tendsto (laplaceMode a) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have H:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a.re A
    simp only [Real.rpow_one] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with p hp
    exact (laplace_norm a hp).symm
  have L:Tendsto (laplacePrimitive a) atTop (𝓝 0):=by
    unfold laplacePrimitive
    simpa only [sub_zero,zero_div] using (R.div_const (-a)).sub (E.div_const (a^2))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun p _=>primitive_jet Az p) (laplace_integrable A) L]
  simp [laplacePrimitive,laplaceMode,expMode]
#print axioms exact_laplace
#print axioms absolute_laplace
end AdS5CFT4.Gauge.Rindler

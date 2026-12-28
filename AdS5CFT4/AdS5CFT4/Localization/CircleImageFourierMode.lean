import AdS5CFT4.Localization.CircleImageAverage
import AdS5CFT4.Localization.CircleImageFourier
/-! # Literal periodic Fourier coefficients, not just full-line transforms
Unfold translated cells with the actual integer Fourier phase.
Each integrand's norm is the previous nonnegative image kernel,
so the actual Bochner integral can be exchanged with the image
series. This gives every Fourier coefficient from the independently
computed full-line transform. In the M2 case the exact coefficient
is π/(8L r^5)(3+3b+b²)e^{-b}, b=2π|k|r/L. We do not need a
formal Fourier reconstruction or an assumed instanton amplitude.
-/
noncomputable section
open Real Complex MeasureTheory Filter Set
open scoped Topology Interval
namespace AdS5CFT4.Localization.CircleImageFourierMode
open CircleImageKernel CircleImageAverage CircleImageFourier
open AdS4CFT3.MellinContactDoubleFourier

def normCoeff(p h:ℝ)(k:ℤ):ℂ:=
  ∫t in (0:ℝ)..1,phase t k*(normalized p h t:ℂ)
def physicalCoeff(p r L:ℝ)(k:ℤ):ℂ:=
  ∫t in (0:ℝ)..1,phase t k*(physical p r L (L*t):ℂ)

theorem actual_integer_phase(t:ℝ)(n k:ℤ):phase (t+n) k=phase t k:=by
  unfold phase
  have E:((-2*Real.pi*(t+n)*k:ℝ):ℂ)*Complex.I=
      ((-2*Real.pi*t*k:ℝ):ℂ)*Complex.I+(((-n*k:ℤ):ℂ)*(2*Real.pi*Complex.I)):=
    by push_cast;ring
  rw [E,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
def cellTerm(p h:ℝ)(k n:ℤ)(t:ℝ):ℂ:=phase t k*(scaled p h (t+n):ℂ)
def lineTerm(p h:ℝ)(k:ℤ)(t:ℝ):ℂ:=phase t k*(scaled p h t:ℂ)
theorem actual_norm(p h:ℝ)(k n:ℤ)(t:ℝ):
    ‖cellTerm p h k n t‖=scaled p h (t+n):=by
  simp [cellTerm,norm_mul,phase_norm,abs_of_pos (scaled_pos p h _)]
theorem cell_L1(p h:ℝ)(k n:ℤ):Integrable (cellTerm p h k n) (volume.restrict (Ioc 0 1)):=by
  apply (cell_integrable p h n).mono'
  · apply Continuous.aestronglyMeasurable
    unfold cellTerm phase
    apply Continuous.mul (by fun_prop)
    exact Complex.continuous_ofReal.comp ((scaled_cont p h).comp (by fun_prop))
  · exact Eventually.of_forall fun t↦le_of_eq (actual_norm p h k n t)
theorem line_L1{p h:ℝ}(P:1 ≤ p)(H:0<h)(k:ℤ):Integrable (lineTerm p h k):=by
  apply (scaled_integrable P H.ne').mono'
  · apply Continuous.aestronglyMeasurable
    unfold lineTerm phase
    exact Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp (scaled_cont p h))
  · filter_upwards [] with t
    simpa [cellTerm,lineTerm] using le_of_eq (actual_norm p h k 0 t)
theorem actual_unfolding{p h:ℝ}(P:1 ≤ p)(H:0<h)(k:ℤ):
    normCoeff p h k=((h⁻¹:ℝ):ℂ)*transform p 1 (k/h):=by
  have S:=scaled_integrable P H.ne'
  have E:=S.hasSum_intervalIntegral_comp_add_int
  have B:Summable (fun n:ℤ↦∫t in Ioc (0:ℝ) 1,‖cellTerm p h k n t‖):=by
    simp_rw [actual_norm,←intervalIntegral.integral_of_le zero_le_one]
    exact E.summable
  have Q:=integral_tsum_of_summable_integral_norm (μ:=volume.restrict (Ioc (0:ℝ) 1))
    (cell_L1 p h k) B
  simp_rw [←intervalIntegral.integral_of_le zero_le_one] at Q
  have F:∀t:ℝ,(∑'n,cellTerm p h k n t)=phase t k*(normalized p h t:ℂ):=by
    intro t
    unfold cellTerm normalized
    rw [tsum_mul_left,Complex.ofReal_tsum]
  simp_rw [F] at Q
  unfold normCoeff
  rw [←Q]
  have U:∀n:ℤ,cellTerm p h k n=(fun t:ℝ↦lineTerm p h k (t+n)):=by
    intro n;funext t;unfold cellTerm lineTerm;rw [actual_integer_phase]
  simp_rw [U]
  rw [(line_L1 P H k).hasSum_intervalIntegral_comp_add_int.tsum_eq]
  have G:lineTerm p h k=(fun x:ℝ↦integrand p 1 (k/h) (h*x)):=by
    funext x;unfold lineTerm integrand phase scaled CircleImageKernel.unit kernel
    have V:(-2*Real.pi*x*k:ℝ)= -2*Real.pi*(h*x)*(k/h):=by field_simp [H.ne']
    rw [V];simp
  rw [G,Measure.integral_comp_mul_left]
  simp [transform,Real.norm_eq_abs,abs_of_pos H,Complex.real_smul]

theorem actual_physical_coeff{p r L:ℝ}(P:1 ≤ p)(R:0<r)(L0:0<L)(k:ℤ):
    physicalCoeff p r L k=((r^(-2*p):ℝ):ℂ)*normCoeff p (L/r) k:=by
  unfold physicalCoeff normCoeff
  simp_rw [actual_scaling p R L0,Complex.ofReal_mul]
  have E(t:ℝ):phase t k*((r^(-2*p):ℝ):ℂ)*(normalized p (L/r) t:ℂ)=
      ((r^(-2*p):ℝ):ℂ)*(phase t k*(normalized p (L/r) t:ℂ)):=by ring
  simp_rw [←mul_assoc,E]
  rw [intervalIntegral.integral_const_mul]

def attenuation(r L:ℝ)(k:ℤ):ℝ:=2*Real.pi*|(k:ℝ)| *r/L
def coefficient3(r L:ℝ)(k:ℤ):ℝ:=
  Real.pi/(8*L*r^5)*(3+3*attenuation r L k+(attenuation r L k)^2)*Real.exp (-attenuation r L k)
theorem M2_fourier_coefficient{r L:ℝ}(R:0<r)(L0:0<L)(k:ℤ):
    physicalCoeff 3 r L k=(coefficient3 r L k:ℂ):=by
  rw [actual_physical_coeff (by norm_num:1 ≤ (3:ℝ)) R L0,actual_unfolding (by norm_num) (div_pos L0 R),
    actual_transform3 (by norm_num :0<(1:ℝ))]
  have E:freq ((k:ℝ)/(L/r))=attenuation r L k:=by
    unfold freq attenuation
    rw [abs_div,abs_of_pos (div_pos L0 R)]
    field_simp [R.ne',L0.ne'] <;> ring
  unfold closed3 coefficient3
  rw [E]
  push_cast
  norm_num [Real.rpow_neg R.le,Real.rpow_natCast,div_inv_eq_mul]
  field_simp [Complex.ofReal_ne_zero.mpr R.ne',Complex.ofReal_ne_zero.mpr L0.ne']
  <;>ring
#print axioms actual_unfolding
#print axioms M2_fourier_coefficient
end AdS5CFT4.Localization.CircleImageFourierMode

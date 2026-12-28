import AdS5CFT4.Moduli.LLMBargmannSea
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! Exact nonradial displacement of genuine complex Bargmann states.
The original probability density and actual complex Lebesgue
translation, not a formal transformation of droplet moments, prove
the measured finite-rank Gram and pointwise Husimi identity. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Displacement
open AdS4CFT3.D4FluxActualBargmannProbabilityMeasure (μ density density_coe density_measurable bare bare_overlap bare_integrable)
open Complex Real MeasureTheory Finset
open scoped ComplexConjugate

def exponent(a z:ℂ):ℂ:=conj a*z-(‖a‖^2/2:ℝ)
def multiplier(a z:ℂ):ℂ:=Complex.exp (exponent a z)
def shift(a:ℂ)(f:ℂ→ℂ)(z:ℂ):ℂ:=multiplier a z*f (z-a)

theorem exponent_norm(a z:ℂ):2*(exponent a z).re-‖z‖^2= -‖z-a‖^2:=by
  unfold exponent
  simp only [Complex.sub_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
    Complex.sq_norm,Complex.normSq_apply,Complex.sub_im]
  ring

theorem actual_weighted_norm(a z:ℂ):
    Real.exp (-(‖z‖^2))*‖multiplier a z‖^2=Real.exp (-(‖z-a‖^2)):=by
  unfold multiplier
  rw [Complex.norm_exp,←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  linear_combination exponent_norm a z

theorem gaussian_density_shift(a z:ℂ):
    (density z:ℝ)*‖multiplier a z‖^2=(density (z-a):ℝ):=by
  rw [density_coe,density_coe,mul_assoc,actual_weighted_norm]

theorem pair_pointwise(a:ℂ)(f g:ℂ→ℂ)(z:ℂ):
    (density z:ℝ) • (conj (shift a f z)*shift a g z)=
      (density (z-a):ℝ) • (conj (f (z-a))*g (z-a)):=by
  unfold shift
  have J:conj (multiplier a z)*multiplier a z=(‖multiplier a z‖^2:ℝ):=by
    rw [mul_comm,Complex.mul_conj'];push_cast;rfl
  rw [Complex.real_smul,Complex.real_smul,map_mul]
  calc
    _=((density z:ℂ)*conj (multiplier a z)*multiplier a z)*(conj (f (z-a))*g (z-a)):=by ring
    _=_:=by rw [mul_assoc (density z:ℂ),J,←Complex.ofReal_mul,gaussian_density_shift]

theorem measured_pair(a:ℂ)(f g:ℂ→ℂ):
    (∫z,conj (shift a f z)*shift a g z ∂μ)=∫z,conj (f z)*g z ∂μ:=by
  rw [μ,integral_withDensity_eq_integral_smul density_measurable,
    integral_withDensity_eq_integral_smul density_measurable]
  simp_rw [NNReal.smul_def,pair_pointwise]
  let F:ℂ→ℂ:=fun z=>(density z:ℝ) • (conj (f z)*g z)
  change (∫z:ℂ,F (z-a))=∫z:ℂ,F z
  simp_rw [sub_eq_add_neg]
  exact integral_add_right_eq_self (μ:=(volume:Measure ℂ)) F (-a)

theorem measured_pair_integrable(a:ℂ)(f g:ℂ→ℂ)
    (h:Integrable (fun z=>conj (f z)*g z) μ):
    Integrable (fun z=>conj (shift a f z)*shift a g z) μ:=by
  rw [μ,integrable_withDensity_iff_integrable_smul density_measurable] at h ⊢
  simp_rw [NNReal.smul_def] at h ⊢
  simp_rw [pair_pointwise]
  simpa only [Function.comp_def,sub_eq_add_neg] using
    (measurePreserving_add_right (volume:Measure ℂ) (-a)).integrable_comp_of_integrable h

def shiftedProjector(a:ℂ)(S:Finset ℕ)(z w:ℂ):ℂ:=
    multiplier a z*conj (multiplier a w)*projector S (z-a) (w-a)
def shiftedHusimi(a:ℂ)(S:Finset ℕ)(z:ℂ):ℝ:=
    Real.exp (-(‖z‖^2))*(shiftedProjector a S z z).re

theorem exact_husimi_translation(a:ℂ)(S:Finset ℕ)(z:ℂ):
    shiftedHusimi a S z=coherentFill S (z-a):=by
  unfold shiftedHusimi shiftedProjector coherentFill
  rw [Complex.mul_conj',←Complex.ofReal_pow,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,←mul_assoc,actual_weighted_norm]

theorem filled_shift_exact(N:ℕ)(a z:ℂ):
    shiftedHusimi a (range N) z=seaProfile N (‖z-a‖^2):=by
  rw [exact_husimi_translation,ground_symbol]

#print axioms measured_pair
#print axioms measured_pair_integrable
#print axioms filled_shift_exact
end AdS5CFT4.Moduli.LLM.Displacement

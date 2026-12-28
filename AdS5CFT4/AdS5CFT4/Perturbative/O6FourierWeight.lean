import AdS5CFT4.Perturbative.O6DiluteKernel
import AdS5CFT4.Perturbative.XXXHalfFilledSech
import AdS5CFT4.Perturbative.XXXHalfFilledCauchy
import Mathlib.Analysis.Fourier.Convolution

/-! Exact physical Fourier weight (0805.4194 Eq.68) is the sum of a
sech multiplier and its product with a Cauchy multiplier. This is the
actual arbitrary-cutoff maximum-charge channel, not the prior small-B approximation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Dilute
open Real Set MeasureTheory Filter
open scoped FourierTransform Convolution
open XXX.HalfFilled (rootDensity root_L1 root_cont root_fourier root_mass decay cauchy cauchy_L1 cauchy_fourier cauchy_cont)
open AdS4CFT3.MellinContactDoubleFourier (phase formula)
set_option backward.isDefEq.respectTransparency false

def spectral(ξ:ℝ):ℂ:=(weight (π^2*|ξ|):ℂ)
def halfKernel(x:ℝ):ℂ:=((π:ℂ)⁻¹)*rootDensity (x/π)
def cauchyKernel(x:ℝ):ℂ:=cauchy (π/2) x

theorem weight_split(t:ℝ):weight t=(1+exp (-t))/(2*cosh t):=by
  unfold weight
  rw [cosh_eq,exp_neg,show exp (2*t)=(exp t)^2 by rw [two_mul,exp_add,pow_two]]
  field_simp [(exp_pos t).ne'] <;>ring

theorem spectral_split(ξ:ℝ):spectral ξ=
    rootDensity (π*ξ)+rootDensity (π*ξ)*decay (π/2) ξ:=by
  unfold spectral rootDensity decay
  rw [weight_split,show π^2*|ξ|=|π*(π*ξ)| by
    rw [abs_mul,abs_mul,abs_of_pos pi_pos];ring]
  rw [show ∀x:ℝ,cosh |x|=cosh x by intro x;rcases le_total 0 x with H|H <;>
    simp [abs_of_nonneg,abs_of_nonpos,H,cosh_neg]]
  have E:-(|π*(π*ξ)|)=-2*π*(π/2)*|ξ|:=by
    rw [abs_mul,abs_mul,abs_of_pos pi_pos];ring
  rw [E]
  push_cast
  ring

theorem halfKernel_L1:Integrable halfKernel:=by
  unfold halfKernel
  have H:=((integrable_comp_mul_left_iff rootDensity (inv_ne_zero pi_ne_zero)).mpr root_L1).const_mul ((π:ℂ)⁻¹)
  convert H using 1
  funext x
  simp only [div_eq_mul_inv,mul_comm x π⁻¹]

theorem halfKernel_cont:Continuous halfKernel:=
  continuous_const.mul (root_cont.comp (by fun_prop))

theorem halfKernel_transform(ξ:ℝ):𝓕 halfKernel ξ=rootDensity (π*ξ):=by
  rw [formula]
  let h:ℝ→ℂ:=fun y=>phase y (π*ξ)*rootDensity y
  have E:(fun x=>phase x ξ*halfKernel x)=fun x=>(π:ℂ)⁻¹*h (π⁻¹*x):=by
    funext x
    have J:phase x ξ=phase (π⁻¹*x) (π*ξ):=by
      unfold phase;congr 1;push_cast;field_simp [pi_ne_zero] <;>ring
    unfold halfKernel h
    rw [J,div_eq_mul_inv,mul_comm x]
    ring
  rw [E,integral_const_mul,Measure.integral_comp_mul_left h π⁻¹,
    inv_inv,abs_of_pos pi_pos,Complex.real_smul]
  have H:(∫y:ℝ,h y)=𝓕 rootDensity (π*ξ):=by rw [formula]
  rw [H,root_fourier,←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr pi_ne_zero),one_mul]

theorem spectral_L1:Integrable spectral:=by
  have H:Integrable (fun ξ:ℝ=>rootDensity (π*ξ)) :=
    (integrable_comp_mul_left_iff rootDensity pi_ne_zero).mpr root_L1
  have K:Integrable (fun ξ:ℝ=>rootDensity (π*ξ)*decay (π/2) ξ):=by
    refine H.mul_bdd (c:=1) (by unfold decay;fun_prop) ?_
    exact ae_of_all _ (fun ξ=>by
      unfold decay
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      apply exp_le_one_iff.mpr
      have P:=abs_nonneg ξ
      nlinarith [mul_nonneg (sq_nonneg π) P])
  exact (H.add K).congr (Filter.Eventually.of_forall (fun ξ=>(spectral_split ξ).symm))

#print axioms spectral_split
#print axioms halfKernel_transform
#print axioms spectral_L1
end AdS5CFT4.Perturbative.O6Dilute

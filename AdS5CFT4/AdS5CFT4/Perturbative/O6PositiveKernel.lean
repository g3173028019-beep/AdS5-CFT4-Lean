import AdS5CFT4.Perturbative.O6FourierInverse
import AdS5CFT4.Perturbative.XXXHalfFilledLieb

/-! Literal physical O(6) scattering density is a strictly positive
half-mass sech plus a half-mass Cauchy convolution. This exact
decomposition follows from the full real Fourier kernel, not a fitted
positive approximation at small rapidity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Dilute
open Real Set Filter MeasureTheory
open scoped FourierTransform Convolution
open XXX.HalfFilled (rootDensity root_even conv conv_read conv_cont conv_L1 conv_transform
  cauchy cauchy_bounded cauchy_cont transform_add)
set_option backward.isDefEq.respectTransparency false

def positiveCandidate:ℝ→ℂ:=halfKernel+conv (π/2) halfKernel

theorem halfKernel_literal(x:ℝ):halfKernel x=((1/(2*π*cosh x):ℝ):ℂ):=by
  unfold halfKernel rootDensity
  rw [show π*(x/π)=x by field_simp [pi_ne_zero]]
  push_cast
  ring

theorem halfKernel_even(x:ℝ):halfKernel (-x)=halfKernel x:=by
  rw [halfKernel_literal,halfKernel_literal,cosh_neg]

theorem halfKernel_pos(x:ℝ):0<(halfKernel x).re:=by
  rw [halfKernel_literal,Complex.ofReal_re];positivity

theorem positive_cont:Continuous positiveCandidate:=
  halfKernel_cont.add (conv_cont (by positivity :0<π/2) halfKernel_L1)

theorem positive_L1:Integrable positiveCandidate:=
  halfKernel_L1.add (conv_L1 (by positivity :0<π/2) halfKernel_L1)

theorem positive_transform(ξ:ℝ):𝓕 positiveCandidate ξ=spectral ξ:=by
  unfold positiveCandidate
  rw [transform_add halfKernel_L1 (conv_L1 (by positivity :0<π/2) halfKernel_L1),
    conv_transform (by positivity :0<π/2) halfKernel_L1,halfKernel_transform,spectral_split]
  ring

theorem actual_kernel_decomposition(x:ℝ):kernel x=(positiveCandidate x).re:=by
  have E:𝓕 positiveCandidate=spectral:=funext positive_transform
  have H:Integrable (𝓕 positiveCandidate):=by rw [E];exact spectral_L1
  have P:=positive_cont.fourierInv_fourier_eq positive_L1 H
  rw [E] at P
  have R:=congrFun P x
  rw [Real.fourierInv_eq_fourier_neg] at R
  have T:=congrArg Complex.re R
  rw [physical_kernel_inverse,kernel_even] at T
  exact T

theorem convolution_integrand(x:ℝ):Integrable (fun y:ℝ=>cauchy (π/2) y*halfKernel (x-y)):=by
  have H:Integrable (fun y:ℝ=>halfKernel (x-y)):=by
    apply (halfKernel_L1.comp_sub_right x).congr
    apply ae_of_all
    intro y
    change halfKernel (y-x)=halfKernel (x-y)
    rw [show x-y= -(y-x) by ring,halfKernel_even]
  obtain ⟨C,HC⟩:=cauchy_bounded (by positivity :0<π/2)
  exact H.bdd_mul (cauchy_cont (by positivity :0<π/2)).aestronglyMeasurable
    (ae_of_all _ (fun y=>HC ⟨y,rfl⟩))

theorem conv_real_nonneg(x:ℝ):0≤(conv (π/2) halfKernel x).re:=by
  rw [conv_read]
  have E:(∫y:ℝ,(cauchy (π/2) y*halfKernel (x-y)).re)=
      (∫y:ℝ,cauchy (π/2) y*halfKernel (x-y)).re:=integral_re (convolution_integrand x)
  rw [←E]
  apply integral_nonneg
  intro y
  change 0≤(cauchy (π/2) y*halfKernel (x-y)).re
  rw [halfKernel_literal]
  unfold XXX.HalfFilled.cauchy
  rw [←Complex.ofReal_mul,Complex.ofReal_re]
  positivity

theorem physical_kernel_positive(x:ℝ):0<kernel x:=by
  rw [actual_kernel_decomposition]
  change 0<(halfKernel x+conv (π/2) halfKernel x).re
  rw [Complex.add_re]
  exact add_pos_of_pos_of_nonneg (halfKernel_pos x) (conv_real_nonneg x)

theorem physical_kernel_L1:Integrable kernel:=by
  exact positive_L1.re.congr (ae_of_all _ (fun x=>(actual_kernel_decomposition x).symm))

theorem physical_kernel_mass:(∫x:ℝ,kernel x)=1:=by
  have E:(∫x:ℝ,(positiveCandidate x).re)=(∫x:ℝ,positiveCandidate x).re:=integral_re positive_L1
  have H:=positive_transform 0
  rw [AdS4CFT3.MellinContactDoubleFourier.formula] at H
  simp only [AdS4CFT3.MellinContactDoubleFourier.phase,mul_zero,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,one_mul] at H
  rw [show kernel=(fun x=>(positiveCandidate x).re) from funext actual_kernel_decomposition,E,H]
  unfold spectral weight
  simp

#print axioms actual_kernel_decomposition
#print axioms physical_kernel_positive
#print axioms physical_kernel_mass
end AdS5CFT4.Perturbative.O6Dilute

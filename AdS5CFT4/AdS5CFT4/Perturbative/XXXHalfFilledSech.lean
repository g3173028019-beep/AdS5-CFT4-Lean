import AdS5CFT4.Perturbative.XXXHalfFilledProfile
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Inversion
/-! # The genuine half-filled XXX candidate density and its Fourier transform.
Reuse the previously verified general complex Euler log-beta Fourier
identity (dimension-independent mathematics only). At a=b=1/2
and after exact real scaling this becomes the actual positive
density 1/(2 cosh πu), not a formal root distribution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.HalfFilled
open Real Complex Set MeasureTheory Filter
open scoped FourierTransform Topology
open AdS5CFT4.SUSY.BetaContour
open AdS4CFT3.MellinContactDoubleFourier
set_option backward.isDefEq.respectTransparency false
theorem scaled_fourier (ξ:ℝ):
    𝓕 rootDensity ξ=((2*π:ℝ)⁻¹:ℂ)*(𝓕 (profile (1/2) (1/2)) (ξ/(2*π))) :=by
  rw [formula,formula]
  let h:ℝ→ℂ:=fun t=>phase t (ξ/(2*π))*profile (1/2) (1/2) t
  have E:(fun x=>phase x ξ*rootDensity x)=fun x=>h ((2*π)*x):=by
    funext x;unfold h
    rw [root_profile]
    have H:phase x ξ=phase ((2*π)*x) (ξ/(2*π)):=by
      unfold phase;congr 1;push_cast;field_simp [Real.pi_ne_zero] <;>ring
    rw [H]
  rw [E,Measure.integral_comp_mul_left h (2*π)]
  rw [abs_of_pos (inv_pos.mpr (by positivity:0<(2*π:ℝ))),Complex.real_smul,Complex.ofReal_inv]
theorem half_ratio (ξ:ℝ):
    ratio (((1/2:ℝ):ℂ)+freq (ξ/(2*π))) (((1/2:ℝ):ℂ)-freq (ξ/(2*π)))=(π:ℂ)/((Real.cosh (π*ξ):ℝ):ℂ):=by
  have E:freq (ξ/(2*π))= -(ξ:ℂ)*Complex.I:=by unfold freq;push_cast;field_simp [pi_ne_zero] <;>ring
  rw [E]
  push_cast
  unfold ratio
  rw [show (1/2:ℂ)+(-(ξ:ℂ)*Complex.I)+(1/2-(-(ξ:ℂ)*Complex.I))=1 by ring,Complex.Gamma_one,div_one,
    show (1/2:ℂ)-(-(ξ:ℂ)*Complex.I)=1-((1/2)+(-(ξ:ℂ)*Complex.I)) by ring,Complex.Gamma_mul_Gamma_one_sub]
  congr 1
  rw [show (π:ℂ)*(1/2+(-(ξ:ℂ)*Complex.I))=(π:ℂ)/2-((π*ξ:ℝ):ℂ)*Complex.I by push_cast;ring,
    Complex.sin_pi_div_two_sub,Complex.cos_mul_I]
  push_cast;rfl
theorem root_fourier (ξ:ℝ):𝓕 rootDensity ξ=rootDensity ξ:=by
  rw [scaled_fourier,transform (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2),half_ratio]
  unfold rootDensity
  push_cast
  field_simp [pi_ne_zero,(Real.cosh_pos (π*ξ)).ne'] <;>ring
theorem root_mass:(∫x:ℝ,rootDensity x)=1/2:=by
  have E:=root_fourier 0
  rw [formula] at E
  simpa [phase,rootDensity] using E
end AdS5CFT4.Perturbative.XXX.HalfFilled
#print axioms AdS5CFT4.Perturbative.XXX.HalfFilled.root_fourier
#print axioms AdS5CFT4.Perturbative.XXX.HalfFilled.root_mass

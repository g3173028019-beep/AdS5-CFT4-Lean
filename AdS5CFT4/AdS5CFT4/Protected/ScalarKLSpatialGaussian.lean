import AdS5CFT4.Protected.ScalarKLPositiveEnergy
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Actual three-spatial-momentum complex Gaussian Fourier kernel
with physics (2π)^−3 measure normalization, not the unit-frequency
Fourier convention substituted without scale. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Real Complex
open scoped RealInnerProductSpace
abbrev P3:=EuclideanSpace ℝ (Fin 3)
def spatialOsc(t:ℝ)(x p:P3):ℂ:=
  Complex.exp (-(t:ℂ)*(‖p‖:ℂ)^2+Complex.I*(⟪x, p⟫:ℂ))
theorem spatial_gaussian(t:ℝ)(ht:0<t)(x:P3):
    (∫p:P3,spatialOsc t x p)=(((Real.pi/t)^(3/2:ℝ))*Real.exp (-‖x‖^2/(4*t)):ℝ):=by
  have H:=GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b:=(t:ℂ)) (by exact ht:0<(t:ℂ).re) Complex.I x
  unfold spatialOsc
  rw [H]
  norm_num [Fintype.card_fin]
  rw [←Complex.ofReal_div]
  have E:=Complex.ofReal_cpow (by positivity:0≤Real.pi/t) (3/2:ℝ)
  simpa only [Complex.ofReal_div,Complex.ofReal_ofNat] using E.symm
lemma spatialOsc_norm(t:ℝ)(x p:P3):‖spatialOsc t x p‖=Real.exp (-t*‖p‖^2):=by
  unfold spatialOsc
  rw [Complex.norm_exp]
  congr 1
  have E:((‖p‖:ℂ)^2).re=‖p‖^2:=by rw [←Complex.ofReal_pow,Complex.ofReal_re]
  simp [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,E]
lemma prefactor(t:ℝ)(ht:0<t):
    (π/t)^(3/2:ℝ)/(2*Real.sqrt π*Real.sqrt t*(2*π)^3)=1/(16*π^2*t^2):=by
  rw [Real.div_rpow Real.pi_pos.le ht.le,show (3/2:ℝ)=1+1/2 by norm_num,
    Real.rpow_add Real.pi_pos,Real.rpow_add ht,Real.rpow_one,Real.rpow_one,
    ←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow]
  have A:Real.sqrt π≠0:=(Real.sqrt_pos.mpr Real.pi_pos).ne'
  have B:Real.sqrt t≠0:=(Real.sqrt_pos.mpr ht).ne'
  field_simp [ht.ne',Real.pi_ne_zero,A,B]
  nlinarith [Real.sq_sqrt ht.le]
#print axioms spatial_gaussian
#print axioms spatialOsc_norm
#print axioms prefactor
end AdS5CFT4.Protected.ScalarKL

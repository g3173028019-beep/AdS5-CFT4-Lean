import AdS5CFT4.Localization.RectangleThetaFourierCoefficients
/-! # Actual full axion-dependent SU(2) conditional rectangle sum
The continuous unit-circle theta function has a truly summable
complex Fourier spectrum. Mathlib's uniform Fourier convergence
theorem reconstructs the actual function, and taking real parts
and pairing ±k yields the complete conditional rectangle series
plus the actual mean. No assertion about the omitted full Young
enumeration, original arbitrary contour, or physical zero sector.
-/
noncomputable section
open Real Complex Filter
open scoped Topology
namespace AdS5CFT4.Localization.RectangleBorel
open InstantonRectangle

def realSpec(y:ℝ)(Y:0 < y)(x:ℝ)(n:ℤ):ℝ:=
    thetaMode n.natAbs y Y*Real.cos (2*π*(n:ℝ)*x)

theorem realSpec_even(y:ℝ)(Y:0 < y)(x:ℝ)(n:ℤ):
    realSpec y Y x (-n)=realSpec y Y x n:=by
  unfold realSpec
  rw [Int.natAbs_neg,Int.cast_neg,show 2*π*(-(n:ℝ))*x= -(2*π*(n:ℝ)*x) by ring,Real.cos_neg]

theorem real_series(y:ℝ)(Y:0 < y)(x:ℝ):
    HasSum (realSpec y Y x) (axion y Y x):=by
  letI:Fact (0 < (1:ℝ)):=⟨by norm_num⟩
  have H:=AddCircle.hasSum_fourier_series_apply_of_summable
    (complexCoeff_summable y Y) (x:AddCircle (1:ℝ))
  have R:=Complex.reCLM.hasSum H
  convert R using 1
  · funext n
    change realSpec y Y x n=
      (AddCircle.fourierCoeff (circleAxion y Y) n • AddCircle.fourier n (x:AddCircle (1:ℝ))).re
    rw [actual_complex_coeff,AddCircle.fourier_coe_apply,smul_eq_mul]
    unfold realSpec
    simp only [Complex.ofReal_one,div_one]
    have E:(2*↑π*I*(n:ℂ)*↑x)=(((2*π*(n:ℝ)*x):ℝ):ℂ)*I:=by push_cast;ring
    rw [E]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.exp_re,Complex.I_re,Complex.I_im,mul_zero,Real.exp_zero,one_mul,
      Complex.mul_im,zero_add,mul_one,add_zero]
  · change axion y Y x=(circleAxion y Y (x:AddCircle (1:ℝ))).re
    rw [circle_coe,Complex.ofReal_re]

theorem reconstruction(y:ℝ)(Y:0 < y)(x:ℝ):
    axion y Y x=thetaMode 0 y Y+
      2*∑'p:ℕ+,Real.exp (-2*(p:ℕ)*(π*y))*sectorAmplitude (p:ℕ) (π*y)*Real.cos (2*π*(p:ℕ)*x):=by
  have S:=real_series y Y x
  rw [←S.tsum_eq,tsum_int_eq_zero_add_two_mul_tsum_pnat (realSpec_even y Y x) S.summable]
  unfold realSpec
  simp only [Int.natAbs_zero,Int.cast_zero,mul_zero,zero_mul,Real.cos_zero,mul_one,nsmul_eq_mul,Nat.cast_ofNat]
  congr 2
  apply tsum_congr
  intro p
  rw [show Int.natAbs ((p:ℕ):ℤ)=(p:ℕ) from Int.natAbs_natCast (p:ℕ),←full_rectangle_theta (p:ℕ) p.pos y Y]
  push_cast <;>rfl
#print axioms reconstruction
end AdS5CFT4.Localization.RectangleBorel

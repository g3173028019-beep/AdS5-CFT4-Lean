import AdS5CFT4.Perturbative.BESDHMFirstCircleJump

/-! Uniform complex Taylor-subtracted trigonometric bounds with
imaginary-part exponential growth. The full finite-coupling Gamma
heat continuation needs the strip |Im a|<1, not a norm disk |a|<1. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Complex MeasureTheory Set Filter

theorem cexpI_norm_upper(z:ℂ):‖Complex.exp (z*I)‖≤Real.exp |z.im|:=by
  rw [Complex.norm_exp_mul_I]
  exact Real.exp_le_exp.mpr (neg_le_abs _)

theorem cexpMinusI_norm_upper(z:ℂ):‖Complex.exp (-z*I)‖≤Real.exp |z.im|:=by
  rw [Complex.norm_exp_mul_I,Complex.neg_im,neg_neg]
  exact Real.exp_le_exp.mpr (le_abs_self _)

theorem complex_cos_growth(z:ℂ):‖Complex.cos z‖≤Real.exp |z.im|:=by
  unfold Complex.cos
  rw [norm_div]
  norm_num
  have A:=norm_add_le (Complex.exp (z*I)) (Complex.exp (-z*I))
  have B:=cexpMinusI_norm_upper z
  simp only [neg_mul] at A B
  linarith [cexpI_norm_upper z,B]

theorem complex_sin_growth(z:ℂ):‖Complex.sin z‖≤Real.exp |z.im|:=by
  unfold Complex.sin
  rw [norm_div,norm_mul,Complex.norm_I,mul_one]
  norm_num
  have A:=norm_sub_le (Complex.exp (-z*I)) (Complex.exp (z*I))
  have B:=cexpMinusI_norm_upper z
  simp only [neg_mul] at A B
  linarith [cexpI_norm_upper z,B]

theorem complex_cos_sub_bound(z:ℂ):
    ‖1-Complex.cos z‖≤2*‖z‖^2*Real.exp |z.im|:=by
  have E:1≤Real.exp |z.im|:=one_le_exp_iff.mpr (abs_nonneg _)
  by_cases H:‖z‖≤1
  · have A:=Complex.cos_bound H
    have B:‖1-(1-z^2/2)‖=‖z‖^2/2:=by
      rw [show (1:ℂ)-(1-z^2/2)=z^2/2 by ring,norm_div,norm_pow]
      norm_num
    have D:=norm_sub_le_norm_sub_add_norm_sub (1:ℂ) (1-z^2/2) (Complex.cos z)
    rw [B,norm_sub_rev (1-z^2/2) (Complex.cos z)] at D
    have P:‖z‖^4≤‖z‖^2:=by
      exact pow_le_pow_of_le_one (norm_nonneg _) H (by decide)
    have Q:2*‖z‖^2≤2*‖z‖^2*Real.exp |z.im|:=le_mul_of_one_le_right (by positivity) E
    linarith [A,D,P,Q,sq_nonneg ‖z‖]
  · have H1:1≤‖z‖^2:=one_le_pow₀ (le_of_not_ge H)
    have A:=norm_sub_le (1:ℂ) (Complex.cos z)
    rw [norm_one] at A
    calc _≤2*Real.exp |z.im|:=by linarith [complex_cos_growth z]
         _≤_:=mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem complex_sin_sub_bound(z:ℂ):
    ‖z-Complex.sin z‖≤2*‖z‖^3*Real.exp |z.im|:=by
  have E:1≤Real.exp |z.im|:=one_le_exp_iff.mpr (abs_nonneg _)
  by_cases H:‖z‖≤1
  · have A:=Complex.sin_bound H
    have B:‖z-(z-z^3/6)‖=‖z‖^3/6:=by
      rw [show z-(z-z^3/6)=z^3/6 by ring,norm_div,norm_pow]
      norm_num
    have D:=norm_sub_le_norm_sub_add_norm_sub z (z-z^3/6) (Complex.sin z)
    rw [B,norm_sub_rev (z-z^3/6) (Complex.sin z)] at D
    have P:‖z‖^5≤‖z‖^3:=pow_le_pow_of_le_one (norm_nonneg _) H (by decide)
    have Q:2*‖z‖^3≤2*‖z‖^3*Real.exp |z.im|:=le_mul_of_one_le_right (by positivity) E
    linarith [A,D,P,Q,pow_nonneg (norm_nonneg z) 3]
  · have H1:1≤‖z‖:=le_of_not_ge H
    have T:‖z‖≤‖z‖^3:=le_self_pow₀ H1 (by decide)
    have U:1≤‖z‖^3:=one_le_pow₀ H1
    have P:‖z‖≤‖z‖^3*Real.exp |z.im|:=T.trans
      (le_mul_of_one_le_right (by positivity) E)
    have Q:Real.exp |z.im|≤‖z‖^3*Real.exp |z.im|:=
      le_mul_of_one_le_left (Real.exp_pos _).le U
    linarith [norm_sub_le z (Complex.sin z),complex_sin_growth z]

#print axioms complex_cos_sub_bound
#print axioms complex_sin_sub_bound
end AdS5CFT4.Perturbative.BES

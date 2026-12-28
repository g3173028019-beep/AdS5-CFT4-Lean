import AdS5CFT4.Perturbative.O6GammaEulerNorm
/-! Actual vertical Gamma ratio decay from the positive Euler
midpoint inequality and the genuine Gamma recurrence. This
quantitative bound suffices for absolute O(6) spectral measure
integrability, even without Stirling. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Strong
open Real Complex

theorem vertical_Gamma_ne(a t:ℝ)(ha:0<a):Complex.Gamma (vertical a t)≠0:=
  Complex.Gamma_ne_zero_of_re_pos (by rw [vertical_re];exact ha)

theorem gammaQ_pos(a t:ℝ)(ha:0<a):0<gammaQ a t:=by
  unfold gammaQ
  exact div_pos (pow_pos (norm_pos_iff.mpr (vertical_Gamma_ne a t ha)) _) (pow_pos (Real.Gamma_pos_of_pos ha) _)

theorem vertical_add_one(a t:ℝ):vertical (a+1) t=vertical a t+1:=by
  unfold vertical
  push_cast
  ring

theorem gammaQ_recurrence(a t:ℝ)(ha:0<a):
    gammaQ (a+1) t=(a^2+t^2)/a^2*gammaQ a t:=by
  unfold gammaQ
  have V:vertical a t≠0:=by
    intro H
    have H':=(congrArg Complex.re H)
    rw [vertical_re,Complex.zero_re] at H'
    exact ha.ne' H'
  rw [vertical_add_one,Complex.Gamma_add_one _ V,Real.Gamma_add_one ha.ne',norm_mul,mul_pow,
    vertical_sqnorm,mul_pow]
  field_simp [ha.ne',(Real.Gamma_pos_of_pos ha).ne']
  <;> ring

theorem gammaQ_abs_bound(a t:ℝ)(ha:0<a):|t| *gammaQ a t≤a*gammaQ (a+1/2) t:=by
  have A:=gammaQ_pos a t ha
  have B:=gammaQ_pos (a+1/2) t (by positivity)
  have H:=gammaQ_midpoint a t ha
  rw [gammaQ_recurrence a t ha] at H
  have M:=mul_le_mul_of_nonneg_right H (sq_nonneg a)
  have E:gammaQ a t*((a^2+t^2)/a^2*gammaQ a t)*a^2=
      (a^2+t^2)*gammaQ a t^2:=by field_simp [ha.ne'] <;> ring
  rw [E] at M
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) A.le) (mul_nonneg ha.le B.le)).mp
  rw [mul_pow,sq_abs,mul_pow]
  nlinarith only [M,mul_nonneg (sq_nonneg a) (sq_nonneg (gammaQ a t))]

def ratioSq(a t:ℝ):ℝ:=‖Complex.Gamma (vertical a t)‖^2/
  ‖Complex.Gamma (vertical (a+1/2) t)‖^2
def ratioAtZero(a:ℝ):ℝ:=(Real.Gamma a)^2/(Real.Gamma (a+1/2))^2

theorem ratioSq_pos(a t:ℝ)(ha:0<a):0<ratioSq a t:=by
  unfold ratioSq
  exact div_pos (pow_pos (norm_pos_iff.mpr (vertical_Gamma_ne a t ha)) _)
    (pow_pos (norm_pos_iff.mpr (vertical_Gamma_ne (a+1/2) t (by positivity))) _)

theorem ratioAtZero_pos(a:ℝ)(ha:0<a):0<ratioAtZero a:=by
  unfold ratioAtZero
  exact div_pos (pow_pos (Real.Gamma_pos_of_pos ha) _)
    (pow_pos (Real.Gamma_pos_of_pos (by positivity:0<a+1/2)) _)

theorem gamma_ratio_bound(a t:ℝ)(ha:0<a):|t| *ratioSq a t≤a*ratioAtZero a:=by
  have A:0<(Real.Gamma a)^2:=pow_pos (Real.Gamma_pos_of_pos ha) _
  have B:0<(Real.Gamma (a+1/2))^2:=pow_pos (Real.Gamma_pos_of_pos (by positivity:0<a+1/2)) _
  have C:0<‖Complex.Gamma (vertical (a+1/2) t)‖^2:=
    pow_pos (norm_pos_iff.mpr (vertical_Gamma_ne (a+1/2) t (by positivity))) _
  have H:=gammaQ_abs_bound a t ha
  unfold gammaQ at H
  simp only [←mul_div_assoc] at H
  have K:=(div_le_div_iff₀ A B).mp H
  unfold ratioSq ratioAtZero
  simp only [←mul_div_assoc]
  apply (div_le_div_iff₀ C B).mpr
  simpa only [mul_assoc,mul_comm,mul_left_comm] using K

#print axioms gamma_ratio_bound
end AdS5CFT4.Perturbative.O6Strong

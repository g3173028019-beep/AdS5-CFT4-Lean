import AdS5CFT4.Localization.SphereYMFluxContourSeries
import AdS5CFT4.Localization.WindingSaddleTail
/-! # Positive-argument Laguerre: globally valid oscillatory coefficient bound
The real part of z/(1-z) is minimized at the *opposite* end of the contour;
there is no termwise positive Laguerre estimate. -/
noncomputable section
open Real Filter MeasureTheory
open Complex (I)
namespace AdS5CFT4.Localization.SphereYMHeat
open HighWinding
theorem circle_fraction_real {r : ℝ} (hr : 0≤r) (hr' : r<1) (t : ℝ) :
    (circleZ r t/(1-circleZ r t)).re =
      (r*cos t-r^2)/windingDen r t := by
  unfold circleZ
  simp only [Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,zero_sub,add_zero,zero_add,
    neg_zero,one_mul,Complex.exp_re,Complex.exp_im,Real.exp_zero]
  have D : (1-r*cos t)^2+(r*sin t)^2=windingDen r t := by
    unfold windingDen
    linear_combination r^2*(Real.sin_sq_add_cos_sq t)
  have E : (r*cos t)*(1-r*cos t)+(r*sin t)*(-(r*sin t))=r*cos t-r^2 := by
    linear_combination -r^2*(Real.sin_sq_add_cos_sq t)
  convert congrArg₂ (fun a b : ℝ ↦ a/b) E D using 1 <;> ring
theorem circle_fraction_lower {r : ℝ} (hr : 0≤r) (hr' : r<1) (t : ℝ) :
    -r/(1+r) ≤ (circleZ r t/(1-circleZ r t)).re := by
  rw [circle_fraction_real hr hr',div_le_div_iff₀ (by linarith : 0<1+r) (den_pos hr hr' t)]
  have H : 0≤r*(1-r)*(1+cos t) :=
    mul_nonneg (mul_nonneg hr (by linarith)) (by linarith [neg_one_le_cos t])
  unfold windingDen
  nlinarith only [H]
def signedKernel (c r : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (1-circleZ r t)⁻¹^2*Complex.exp ((-c:ℂ)*circleZ r t/(1-circleZ r t))*wave (-(n:ℤ)) t
theorem signed_kernel_bound {c r : ℝ} (hc : 0≤c) (hr : 0≤r) (hr' : r<1)
    (n : ℕ) (t : ℝ) :
    ‖signedKernel c r n t‖≤(1-r)⁻¹^2*Real.exp (c*r/(1+r)) := by
  have D : 1-r≤‖1-circleZ r t‖ := by
    have H := norm_sub_norm_le (1:ℂ) (circleZ r t)
    rwa [norm_one,circleZ_norm hr] at H
  have B : ‖1-circleZ r t‖⁻¹≤(1-r)⁻¹ :=
    (inv_le_inv₀ (by linarith [D] : 0<‖1-circleZ r t‖) (by linarith : 0<1-r)).2 D
  have E : ((-c:ℂ)*circleZ r t/(1-circleZ r t)).re ≤ c*r/(1+r) := by
    rw [mul_div_assoc,←Complex.ofReal_neg,Complex.re_ofReal_mul]
    have H := mul_le_mul_of_nonpos_left (circle_fraction_lower hr hr' t) (neg_nonpos.mpr hc)
    convert H using 1 <;> ring
  unfold signedKernel
  rw [norm_mul,norm_mul,wave_norm,mul_one,norm_pow,norm_inv,Complex.norm_exp]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) B 2) (Real.exp_le_exp.mpr E)
    (Real.exp_nonneg _) (by positivity)
theorem positive_laguerre_bound {c r : ℝ} (hc : 0≤c) (hr : 0<r) (hr' : r<1) (n : ℕ) :
    |associatedAtNeg (n+1) (-c)|≤(1-r)⁻¹^2*Real.exp (c*r/(1+r))/r^n := by
  have H := norm_integral_le_of_norm_le_const
    (μ:=cut) (f:=signedKernel c r n) (Eventually.of_forall (signed_kernel_bound hc hr.le hr' n))
  have E : (∫t,signedKernel c r n t ∂cut)=(2*π:ℂ)*(r:ℂ)^n*(associatedAtNeg (n+1) (-c):ℂ) := by
    unfold signedKernel
    simpa only [Complex.ofReal_neg] using signed_exact_coefficient (-c) hr.le hr' n
  rw [E,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le,Complex.norm_real,Real.norm_eq_abs] at H
  have P : ‖(2*π:ℂ)‖=2*π := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg pi_pos.le];norm_num
  rw [P] at H
  rw [Measure.real,cut_mass,ENNReal.toReal_ofReal (by positivity : 0≤2*π)] at H
  apply (le_div_iff₀ (pow_pos hr n)).2
  exact le_of_mul_le_mul_left (by nlinarith only [H] : (2*π)*(|associatedAtNeg (n+1) (-c)| * r^n)≤
    (2*π)*((1-r)⁻¹^2*Real.exp (c*r/(1+r)))) (by positivity)
#print axioms positive_laguerre_bound
end AdS5CFT4.Localization.SphereYMHeat

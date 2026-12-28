import AdS5CFT4.Localization.WindingContourFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! # Global Gaussian tail for the true high winding contour
The saddle radius is r, 0<r<1. The extensive argument per color is
(1-r)^2/r. The phase is centered exactly, not to a finite order. -/
noncomputable section
open Real
open Complex (I)
namespace AdS5CFT4.Localization.HighWinding
def windingPhase (r t : ℝ) : ℂ :=
  (1-(r:ℂ))*(Complex.exp (I*(t:ℂ))-1)/(1-circleZ r t)-I*(t:ℂ)
def windingAmp (r t : ℝ) : ℂ := circleZ r t/(1-circleZ r t)^2
def windingVar (r : ℝ) : ℝ := (1+r)/(1-r)
def windingDen (r t : ℝ) : ℝ := 1-2*r*cos t+r^2
theorem den_ne {r : ℝ} (hr : 0≤r) (hr' : r<1) (t : ℝ) : 1-circleZ r t≠0 := by
  intro H
  have E : circleZ r t=1 := by linear_combination -H
  have K := circleZ_norm hr t
  rw [E,norm_one] at K
  linarith
theorem den_pos {r : ℝ} (hr : 0≤r) (hr' : r<1) (t : ℝ) : 0<windingDen r t := by
  have H := mul_nonneg hr (sub_nonneg.mpr (Real.cos_le_one t))
  unfold windingDen
  nlinarith [sq_pos_of_pos (show 0<1-r by linarith)]
theorem den_upper {r : ℝ} (hr : 0≤r) (t : ℝ) : windingDen r t≤(1+r)^2 := by
  have H := mul_nonneg hr (show 0≤1+cos t by linarith [neg_one_le_cos t])
  unfold windingDen;nlinarith
theorem phase_real {r : ℝ} (hr : 0≤r) (hr' : r<1) (t : ℝ) :
    (windingPhase r t).re = (1-r)*(1+r)*(cos t-1)/windingDen r t := by
  unfold windingPhase circleZ
  simp only [Complex.sub_re,Complex.sub_im,Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,zero_sub,add_zero,zero_add,
    neg_zero,one_mul,Complex.exp_re,Complex.exp_im,Real.exp_zero]
  have D : (1-r*cos t)^2+(-r*sin t)^2=windingDen r t := by
    unfold windingDen
    linear_combination r^2*(Real.sin_sq_add_cos_sq t)
  have E : (1-r*cos t)*( (1-r)*(cos t-1)) + (- (r*sin t))*((1-r)*sin t)=
      (1-r)*(1+r)*(cos t-1) := by
    linear_combination -(1-r)*r*(Real.sin_sq_add_cos_sq t)
  -- Both numerator and denominator are actual complex components.
  convert congrArg₂ (fun a b : ℝ ↦ a/b) E D using 1 <;> ring
theorem phase_deficit {r : ℝ} (hr : 0≤r) (hr' : r<1) (t : ℝ) :
    (windingPhase r t).re ≤ -(1-r)/(1+r)*(1-cos t) := by
  rw [phase_real hr hr']
  have D := den_pos hr hr' t
  have P : 0<1+r := by linarith
  have Q : 0≤(1-r)*(1+r)*(1-cos t) :=
    mul_nonneg (mul_nonneg (by linarith) P.le) (sub_nonneg.mpr (Real.cos_le_one t))
  have H := div_le_div_of_nonneg_left Q D (den_upper hr t)
  have E : (1-r)*(1+r)*(1-cos t)/(1+r)^2=(1-r)/(1+r)*(1-cos t) := by field_simp [P.ne']
  rw [E] at H
  calc _ = -((1-r)*(1+r)*(1-cos t)/windingDen r t) := by ring
    _ ≤ -((1-r)/(1+r)*(1-cos t)) := neg_le_neg H
    _ = _ := by ring
theorem cosine_quadratic {t : ℝ} (T : |t|≤π) : 2*t^2/π^2≤1-cos t := by
  have A : 0≤|t|/2 := by positivity
  have B : |t|/2≤π/2 := by linarith
  have C := Real.mul_le_sin A B
  have Q : 0≤sin (|t|/2) := by linarith [mul_nonneg (by positivity : 0≤2/π) A]
  have H := pow_le_pow_left₀ (mul_nonneg (by positivity : 0≤2/π) A) C 2
  have E : cos t=1-2*sin (|t|/2)^2 := by
    calc cos t=cos |t| := (Real.cos_abs t).symm
      _=cos (2*(|t|/2)) := by congr 1;ring
      _=_ := Real.cos_two_mul_eq_one_sub _
  rw [E]
  have E2 : (2/π)^2*(|t|/2)^2=t^2/π^2 := by rw [div_pow,div_pow,sq_abs];ring
  have H2 := pow_le_pow_left₀ (mul_nonneg (by positivity : 0≤2/π) A) C 2
  rw [mul_pow,E2] at H2
  rw [show 2*t^2/π^2=2*(t^2/π^2) by ring]
  linarith only [H2]
theorem phase_gaussian {r t : ℝ} (hr : 0≤r) (hr' : r<1) (ht : |t|≤π) :
    (windingPhase r t).re ≤ -((1-r)/(1+r)*2/π^2)*t^2 := by
  have P : 0≤(1-r)/(1+r) := by positivity
  have H := mul_le_mul_of_nonneg_left (cosine_quadratic ht) P
  calc _≤_ := phase_deficit hr hr' t
    _≤_ := by
      calc _ = -((1-r)/(1+r)*(1-cos t)) := by ring
        _ ≤ -((1-r)/(1+r)*(2*t^2/π^2)) := neg_le_neg H
        _ = _ := by ring
theorem amp_bound {r : ℝ} (hr : 0≤r) (hr' : r<1) (t : ℝ) :
    ‖windingAmp r t‖≤r/(1-r)^2 := by
  have D : 1-r≤‖1-circleZ r t‖ := by
    have H := norm_sub_norm_le (1:ℂ) (circleZ r t)
    rwa [norm_one,circleZ_norm hr] at H
  rw [windingAmp,norm_div,norm_pow,circleZ_norm hr]
  exact div_le_div_of_nonneg_left hr (by positivity) (pow_le_pow_left₀ (by linarith) D 2)
#print axioms phase_gaussian
#print axioms amp_bound
end AdS5CFT4.Localization.HighWinding

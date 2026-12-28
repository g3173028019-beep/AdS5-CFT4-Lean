import AdS5CFT4.Localization.VWCP2Shadow

/-! The anomaly is genuinely nonzero in both discrete flux sectors
on the imaginary coupling axis, not just a formal shadow identity. -/
namespace AdS5CFT4.Localization.VWCP2
open Real Complex

theorem imaginary_shadow_real (s:ℝ) {y:ℝ} (hy:0<y) :
    thetaShadow s 0 y=((∑'n:ℤ,damp ((n:ℝ)+s) y:ℝ):ℂ) := by
  have H:Summable (fun n:ℤ=>damp ((n:ℝ)+s) y) := by
    convert shifted_gauss_sum (show 0<2*Real.pi*y by positivity) s using 1
    funext n
    unfold damp;congr 1;ring
  unfold thetaShadow shadow phase
  simp only [mul_zero,neg_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  exact (Complex.ofRealCLM.map_tsum H).symm

theorem imaginary_shadow_positive (s:ℝ) {y:ℝ} (hy:0<y) :
    0<(thetaShadow s 0 y).re := by
  rw [imaginary_shadow_real s hy,Complex.ofReal_re]
  have H:Summable (fun n:ℤ=>damp ((n:ℝ)+s) y) := by
    convert shifted_gauss_sum (show 0<2*Real.pi*y by positivity) s using 1
    funext n
    unfold damp;congr 1;ring
  have N:∀ n:ℤ,0≤damp ((n:ℝ)+s) y:=fun _=>Real.exp_nonneg _
  have P:0<damp ((0:ℤ)+s) y:=Real.exp_pos _
  exact P.trans_le (H.le_tsum (0:ℤ) (fun j _=>N j))

theorem genuinely_nonholomorphic (s:ℝ) {y:ℝ} (hy:0<y) :
    (deriv (fun t:ℝ=>completion s t y) 0+Complex.I*deriv (completion s 0) y)/2≠0 := by
  rw [mode_shadow_form s 0 hy]
  have H:thetaShadow s 0 y≠0 := by
    intro h
    have z:=imaginary_shadow_positive s hy
    rw [h,Complex.zero_re] at z
    exact (lt_irrefl 0) z
  have P:((y^(-3/2:ℝ)/(16*Real.pi):ℝ):ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) P) H

#print axioms genuinely_nonholomorphic
end AdS5CFT4.Localization.VWCP2

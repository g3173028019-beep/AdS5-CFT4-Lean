import Mathlib

/-! Literal imaginary-axis Zhukovsky branch in the auxiliary transfer
matrix (arXiv:1704.07386 Eq.12,14). The outside-cut root is obtained
independently at a≠0 and g>0. At the cut center a=0 the two boundary
roots have the same fourth power, which is all the L=4 source uses.
No full sheet continuation or finite-volume transfer prescription. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTransfer
open Real Complex

def rad(x a:ℝ):ℝ := (|a|+Real.sqrt (a^2+4*x))/2
def signedRad(g a:ℝ):ℝ := if 0≤a then rad (g^2) a else -rad (g^2) a
def xImag(g a:ℝ):ℂ := ((signedRad g a/g:ℝ):ℂ)*I

theorem rad_nonneg(g a:ℝ):0≤rad (g^2) a:=by unfold rad;positivity

theorem rad_quadratic(g a:ℝ):rad (g^2) a^2= |a| * rad (g^2) a+g^2:=by
  unfold rad
  have H:=Real.sq_sqrt (by positivity:0≤a^2+4*g^2)
  nlinarith only [H,sq_abs a]

theorem rad_ge_g(g a:ℝ)(G:0<g):g≤rad (g^2) a:=by
  have H:=rad_quadratic g a
  have T:=mul_nonneg (abs_nonneg a) (rad_nonneg g a)
  exact le_of_sq_le_sq (by linarith: g^2≤rad (g^2) a^2) (rad_nonneg g a)

theorem rad_gt_g(g a:ℝ)(G:0<g)(A:a≠0):g<rad (g^2) a:=by
  have H:=rad_quadratic g a
  have T:=mul_pos (abs_pos.mpr A) (G.trans_le (rad_ge_g g a G))
  have E:g^2<rad (g^2) a^2:=by linarith
  exact lt_of_pow_lt_pow_left₀ 2 (rad_nonneg g a) E

theorem signed_abs(g a:ℝ):|signedRad g a|=rad (g^2) a:=by
  unfold signedRad
  split <;> simp [abs_of_nonneg (rad_nonneg g a)]

theorem signed_quadratic(g a:ℝ):signedRad g a^2=a*signedRad g a+g^2:=by
  have H:=rad_quadratic g a
  unfold signedRad
  split_ifs with A
  · simpa [abs_of_nonneg A] using H
  · have N:a≤0:=le_of_not_ge A
    rw [abs_of_nonpos N] at H
    rw [neg_sq,H]
    ring

theorem signed_nonzero(g a:ℝ)(G:0<g):signedRad g a≠0:=by
  intro E
  have H:=signed_quadratic g a
  rw [E] at H
  nlinarith

theorem imag_norm(g a:ℝ)(G:0<g):‖xImag g a‖=rad (g^2) a/g:=by
  unfold xImag
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos G,signed_abs]

theorem imag_exterior(g a:ℝ)(G:0<g)(A:a≠0):1<‖xImag g a‖:=by
  rw [imag_norm g a G]
  exact (lt_div_iff₀ G).2 (by simpa using rad_gt_g g a G A)

theorem imag_uniformization(g a:ℝ)(G:0<g):
    (g:ℂ)*(xImag g a+(xImag g a)⁻¹)=(a:ℂ)*I:=by
  have S:signedRad g a≠0:=signed_nonzero g a G
  have GC:(g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.ne'
  have SC:(signedRad g a:ℂ)≠0:=Complex.ofReal_ne_zero.mpr S
  have X:xImag g a≠0:=by unfold xImag;push_cast;exact mul_ne_zero (div_ne_zero SC GC) I_ne_zero
  apply mul_right_cancel₀ X
  rw [mul_assoc,add_mul,inv_mul_cancel₀ X]
  unfold xImag
  push_cast
  field_simp [GC]
  have H:((signedRad g a:ℝ):ℂ)^2=(a:ℂ)*(signedRad g a:ℝ)+(g:ℂ)^2:=by
    exact_mod_cast signed_quadratic g a
  linear_combination -H+(((signedRad g a:ℝ):ℂ)^2-(signedRad g a:ℝ)*(a:ℂ))*Complex.I_sq

theorem imaginary_fourth(g a:ℝ)(G:g≠0):
    (g:ℂ)^4*(xImag g a)^4=(rad (g^2) a:ℂ)^4 := by
  unfold xImag
  push_cast
  have H:((signedRad g a:ℝ):ℂ)^4=(rad (g^2) a:ℂ)^4:=by
    unfold signedRad
    split <;> push_cast <;> ring
  have I4:I^4=1:=by rw [show (4:ℕ)=2*2 by rfl,pow_mul,I_sq];norm_num
  rw [mul_pow,div_pow,I4,mul_one]
  field_simp [Complex.ofReal_ne_zero.mpr G]
  exact H

#print axioms imag_uniformization
#print axioms imag_exterior
#print axioms imaginary_fourth
end AdS5CFT4.Perturbative.DefectTransfer

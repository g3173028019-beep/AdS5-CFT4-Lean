import AdS5CFT4.Gauge.RindlerStripKMS
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-! Analytic thermal image identity from the already proved Euler
sine/cotangent product. The actual derivative of π cot(πz) fixes
the second-power normalization, with no formal termwise differentiation. -/
noncomputable section
namespace AdS5CFT4.Gauge.Rindler
open Complex Real Set UpperHalfPlane
open scoped UpperHalfPlane
theorem positive_imag_sine {z:ℂ}(Z:0<z.im):Complex.sin z≠0:=by
  intro H
  obtain ⟨n,E⟩:=Complex.sin_eq_zero_iff.mp H
  have E':z.im=0:=by rw [E];simp [Complex.mul_im]
  linarith
theorem cot_derivative {z:ℂ}(Z:0<z.im):
    HasDerivAt (fun x:ℂ=>(Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*x))
      (-(Real.pi:ℂ)^2/(Complex.sin ((Real.pi:ℂ)*z))^2) z:=by
  let p:ℂ:=Real.pi
  have V:0<(p*z).im:=by unfold p;simp [Complex.mul_im];exact mul_pos Real.pi_pos Z
  have A:HasDerivAt (fun x:ℂ=>p*x) p z:=by simpa using ((hasDerivAt_id' z).const_mul p)
  have C:HasDerivAt (fun x:ℂ=>Complex.cos (p*x)) (-Complex.sin (p*z)*p) z:=
    (Complex.hasDerivAt_cos (p*z)).comp z A
  have S:HasDerivAt (fun x:ℂ=>Complex.sin (p*x)) (Complex.cos (p*z)*p) z:=
    (Complex.hasDerivAt_sin (p*z)).comp z A
  have K:=((C.div S (positive_imag_sine V)).const_mul p)
  change HasDerivAt (fun x:ℂ=>p*Complex.cot (p*x)) (-p^2/(Complex.sin (p*z))^2) z
  unfold Complex.cot
  apply K.congr_deriv
  field_simp [positive_imag_sine V]
  linear_combination -p^2*Complex.sin_sq_add_cos_sq (p*z)
theorem image_identity_unit {z:ℂ}(Z:0<z.im):
    (∑'n:ℤ,1/(z+n)^2)=((Real.pi:ℂ)^2)/(Complex.sin ((Real.pi:ℂ)*z))^2:=by
  have H:z∈upperHalfPlaneSet:=Z
  have E:=iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow (k:=1) (by norm_num) H
  rw [iteratedDerivWithin_one] at E
  have D:derivWithin (fun x:ℂ=>(Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*x)) upperHalfPlaneSet z=
      -(Real.pi:ℂ)^2/(Complex.sin ((Real.pi:ℂ)*z))^2:=
    (cot_derivative Z).hasDerivWithinAt.derivWithin (isOpen_upperHalfPlaneSet.uniqueDiffWithinAt H)
  rw [D] at E
  norm_num at E
  apply neg_injective
  simpa only [one_div,neg_div] using E.symm
theorem image_identity {w:ℂ}(W:0<w.im):
    (∑'n:ℤ,1/(w+(2*(Real.pi:ℂ))*n)^2)=1/(4*(Complex.sin (w/2))^2):=by
  let β:ℂ:=2*(Real.pi:ℂ)
  have βp:β≠0:=mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have Z:0<(w/β).im:=by
    rw [show β=((2*Real.pi:ℝ):ℂ) by unfold β;push_cast;rfl,Complex.div_ofReal_im]
    positivity
  have H:=image_identity_unit Z
  have eq(n:ℤ):1/(w+β*n)^2=β⁻¹^2*(1/(w/β+n)^2):=by
    rw [show w+β*n=β*(w/β+n) by field_simp [βp] <;>ring,mul_pow]
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul,inv_pow]
    ring
  change (∑'n:ℤ,1/(w+β*n)^2)=_
  simp_rw [eq]
  rw [tsum_mul_left,H]
  have D:(Real.pi:ℂ)*(w/β)=w/2:=by unfold β;field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;>ring
  rw [D]
  unfold β
  have πnz:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [div_eq_mul_inv,mul_pow,mul_inv_rev]
  field_simp [πnz]
  ring
#print axioms image_identity
end AdS5CFT4.Gauge.Rindler

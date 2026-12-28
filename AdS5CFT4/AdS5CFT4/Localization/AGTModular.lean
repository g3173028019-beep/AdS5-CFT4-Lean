import AdS5CFT4.Localization.AGTMeasure
/-! Actual modular covariance of the normalized weight-(1,1)
Liouville torus one-point function, including the independent
Cartan measure. Use Mathlib's proven Dedekind eta discriminant
transformations, extract the real positive norm powers, and
apply the exact upper-half-plane transformed imaginary part.
No modular invariance of the unmarked torus at m=0 is assumed. -/
noncomputable section
open Real UpperHalfPlane ModularForm SlashInvariantForm
open scoped MatrixGroups
namespace AdS5CFT4.Localization.AGT
open VafaWittenEta (S T)
lemma eta_norm_S(z:ℍ):
    ‖eta (S z:ℂ)‖^2=‖(z:ℂ)‖*‖eta (z:ℂ)‖^2:=by
  have E:=congrFun discriminant_S_invariant z
  rw [SL_slash_apply] at E
  simp [denom] at E
  have D:discriminant (S z)=(z:ℂ)^12*discriminant z:=by
    have H:=(div_eq_iff (pow_ne_zero 12 (ne_zero z))).mp
       (show discriminant (S z)/(z:ℂ)^12=discriminant z from by simpa [S,div_eq_mul_inv] using E)
    simpa [mul_comm] using H
  have N:=congrArg norm D
  simp only [discriminant,norm_pow,norm_mul] at N
  apply (pow_left_inj₀ (by positivity:0≤‖eta (S z:ℂ)‖^2)
    (by positivity:0≤‖(z:ℂ)‖*‖eta (z:ℂ)‖^2) (by decide:(12:ℕ)≠0)).mp
  rw [mul_pow,←pow_mul,←pow_mul]
  exact N
lemma eta_norm_T(z:ℍ):
    ‖eta (T z:ℂ)‖^2=‖eta (z:ℂ)‖^2:=by
  have E:=congrFun discriminant_T_invariant z
  rw [SL_slash_apply] at E
  rw [show denom ModularGroup.T z=1 by simp [denom],one_zpow,mul_one] at E
  have N:=congrArg norm E
  simp only [T,discriminant,norm_pow] at N
  apply (pow_left_inj₀ (by positivity:0≤‖eta (T z:ℂ)‖^2)
    (by positivity:0≤‖eta (z:ℂ)‖^2) (by decide:(12:ℕ)≠0)).mp
  rw [←pow_mul,←pow_mul]
  exact N
lemma S_im(z:ℍ):(S z).im=z.im/‖(z:ℂ)‖^2:=by
  change (S z:ℂ).im=_
  rw [VafaWittenEta.S_coe,Complex.div_im,Complex.normSq_eq_norm_sq]
  simp [neg_div]
lemma T_im(z:ℍ):(T z).im=z.im:=by
  change (T z:ℂ).im=_
  rw [VafaWittenEta.T_coe]
  simp
theorem covariance_S(z:ℍ):onePoint (S z)=‖(z:ℂ)‖^2*onePoint z:=by
  have N:0<‖(z:ℂ)‖:=norm_pos_iff.mpr z.ne_zero
  have Y:=z.im_pos
  have H:‖eta (z:ℂ)‖≠0:=norm_ne_zero_iff.mpr (eta_ne_zero z.coe_im_pos)
  rw [one_point_exact,one_point_exact,S_im,eta_norm_S,Real.sqrt_div Y.le,Real.sqrt_sq N.le]
  field_simp [N.ne',Y.ne',(sqrt_pos.2 Y).ne',H]
theorem covariance_T(z:ℍ):onePoint (T z)=onePoint z:=by rw [one_point_exact,one_point_exact,T_im,eta_norm_T]
#print axioms covariance_S
#print axioms covariance_T
end AdS5CFT4.Localization.AGT

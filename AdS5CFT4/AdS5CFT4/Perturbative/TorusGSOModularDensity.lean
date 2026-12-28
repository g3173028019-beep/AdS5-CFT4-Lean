import AdS5CFT4.Perturbative.TorusGSOSpinBlocks

/-! Non-vacuous covariance of the measured even-spin-structure
sum; also the supersymmetric signed spin sum with the same
zero-mode factor. No cancellation theorem is used in this file. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GSO
open Complex

def spinNorm(τ:ℂ):ℝ:=‖block3 τ‖^2+‖block4 τ‖^2+‖block2 τ‖^2
def ungradedDensity(τ:ℂ):ℝ:=spinNorm τ/(2*τ.im^4)
def signedDensity(τ:ℂ):ℝ:=‖GSOeven τ‖^2/τ.im^4

theorem spinNorm_T(τ:ℂ):spinNorm (τ+1)=spinNorm τ:=by
  unfold spinNorm
  rw [block3_T,block4_T,block2_T,norm_neg,norm_neg]
  ring

theorem spinNorm_S {τ:ℂ}(h:0<τ.im):
    spinNorm (Sarg τ)=spinNorm τ/‖τ‖^8:=by
  unfold spinNorm
  rw [block3_S h,block4_S h,block2_S h]
  simp only [norm_mul,norm_inv,norm_pow]
  have hn:‖τ‖≠0:=norm_ne_zero_iff.mpr (upper_ne_zero h)
  field_simp [hn]
  ring

theorem im_Sarg(τ:ℂ):(Sarg τ).im=τ.im/‖τ‖^2:=by
  unfold Sarg
  rw [neg_div,one_div,neg_im,inv_im,normSq_eq_norm_sq]
  ring

theorem ungraded_T(τ:ℂ):ungradedDensity (τ+1)=ungradedDensity τ:=by
  unfold ungradedDensity
  rw [spinNorm_T]
  simp

theorem ungraded_S {τ:ℂ}(h:0<τ.im):ungradedDensity (Sarg τ)=ungradedDensity τ:=by
  unfold ungradedDensity
  rw [spinNorm_S h,im_Sarg]
  have hn:‖τ‖≠0:=norm_ne_zero_iff.mpr (upper_ne_zero h)
  field_simp [hn,h.ne']
  <;>ring

theorem signed_T(τ:ℂ):signedDensity (τ+1)=signedDensity τ:=by
  unfold signedDensity
  rw [GSO_T]
  simp

theorem signed_S {τ:ℂ}(h:0<τ.im):signedDensity (Sarg τ)=signedDensity τ:=by
  unfold signedDensity
  rw [GSO_S h,im_Sarg,norm_mul,norm_inv,norm_pow]
  have hn:‖τ‖≠0:=norm_ne_zero_iff.mpr (upper_ne_zero h)
  field_simp [hn,h.ne']
  <;>ring

#print axioms ungraded_T
#print axioms ungraded_S
#print axioms signed_T
#print axioms signed_S
end AdS5CFT4.Perturbative.GSO

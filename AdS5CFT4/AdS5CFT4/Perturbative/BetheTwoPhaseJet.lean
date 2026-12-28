import AdS5CFT4.Perturbative.ThreeMagnonScattering
import AdS5CFT4.Perturbative.BetheTwoSpinNorm

/-! Actual derivative of the rational XXX contact phase about
opposite momenta. The phase variations use the exponential
change of momentum and not an assumed Gaudin matrix. Their
holomorphic derivatives restrict to actual real phase variations. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheTwo
open Complex
open AdS5CFT4.Perturbative.ThreeMagnon (D scatter)

def phaseMove(z t:ℂ):ℂ:=z*Complex.exp (I*t)
theorem move_zero(z:ℂ):phaseMove z 0=z:=by simp [phaseMove]
theorem move_jet(z:ℂ):HasDerivAt (phaseMove z) (I*z) 0:=by
  unfold phaseMove
  convert (((hasDerivAt_id (0:ℂ)).const_mul I).cexp.const_mul z) using 1 <;>simp <;>ring

theorem contact_opposite(z:ℂ)(Z:z≠0)(N:z≠1):scatter z z⁻¹=z⁻¹:=by
  unfold scatter D
  rw [mul_inv_cancel₀ Z,inv_mul_cancel₀ Z]
  have C:1+1-2*z≠0:=by intro E;apply N;linear_combination -E/2
  field_simp [Z,C]
  ring

theorem opposite_D(z:ℂ)(Z:z≠0)(N:z≠1):D z z⁻¹≠0:=by
  unfold D
  rw [mul_inv_cancel₀ Z]
  intro E
  apply N
  linear_combination -E/2

theorem scatter_left_jet(z:ℂ)(Z:z≠0)(N:z≠1):
    HasDerivAt (fun t=>scatter (phaseMove z t) z⁻¹) ((-I/2)*z⁻¹) 0:=by
  have H:=move_jet z
  have A:HasDerivAt (fun t=>D z⁻¹ (phaseMove z t)) I 0:=by
    unfold D
    convert ((H.const_mul z⁻¹).const_add 1).sub_const (2*z⁻¹) using 1
    field_simp [Z] <;> ring
  have B:HasDerivAt (fun t=>D (phaseMove z t) z⁻¹) (I*(1-2*z)) 0:=by
    unfold D
    convert ((H.mul_const z⁻¹).const_add 1).sub (H.const_mul 2) using 1
    field_simp [Z] <;>ring
  have Q: D (phaseMove z 0) z⁻¹≠0:=by rw [move_zero];exact opposite_D z Z N
  convert A.neg.div B Q using 1
  · rfl
  · simp only [Pi.neg_apply,move_zero,D,mul_inv_cancel₀ Z,inv_mul_cancel₀ Z]
    have C:1+1-2*z≠0:=by intro E;apply N;linear_combination -E/2
    field_simp [C,Z]
    ring

theorem scatter_right_jet(z:ℂ)(Z:z≠0)(N:z≠1):
    HasDerivAt (fun t=>scatter z (phaseMove z⁻¹ t)) ((I/2)*z⁻¹) 0:=by
  have H:=move_jet z⁻¹
  have A:HasDerivAt (fun t=>D (phaseMove z⁻¹ t) z) (I*(1-2*z⁻¹)) 0:=by
    unfold D
    convert ((H.mul_const z).const_add 1).sub (H.const_mul 2) using 1
    field_simp [Z] <;>ring
  have B:HasDerivAt (fun t=>D z (phaseMove z⁻¹ t)) I 0:=by
    unfold D
    convert ((H.const_mul z).const_add 1).sub_const (2*z) using 1
    field_simp [Z] <;>ring
  have Q:D z (phaseMove z⁻¹ 0)≠0:=by rw [move_zero];exact opposite_D z Z N
  convert A.neg.div B Q using 1
  · rfl
  · simp only [Pi.neg_apply,move_zero,D,mul_inv_cancel₀ Z,inv_mul_cancel₀ Z]
    have C:1+1-2*z≠0:=by intro E;apply N;linear_combination -E/2
    field_simp [C,Z]
    ring

#print axioms scatter_left_jet
#print axioms scatter_right_jet
end AdS5CFT4.Perturbative.BetheTwo

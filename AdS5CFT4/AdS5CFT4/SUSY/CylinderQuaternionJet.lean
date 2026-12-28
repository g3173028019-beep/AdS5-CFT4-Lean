import AdS5CFT4.SUSY.CylinderQuaternionSpin
/-! Right-invariant seed expressed in the common global left
frame by the actual unit-quaternion spin lift of q^{-1}.
This gives an independently measured derivative in the true
left tangent E_i, not a formal sign-switched connection. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Cylinder
open Matrix BigOperators Dyon Quaternion
open AdS4CFT3.OneLoop.Frame
open scoped Quaternion
lemma qLift_add(q p:H):qLift (q+p)=qLift q+qLift p:=by
 unfold qLift
 simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add]
 push_cast;module
lemma qLift_smul(a:ℝ)(q:H):qLift (a • q)=a • qLift q:=by
 unfold qLift
 simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul,smul_eq_mul]
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 push_cast;module
def rightLin(v:V32):H→ₗ[ℝ]V32 where
 toFun q:=qLift (star q)*ᵥ v
 map_add' q p:=by rw [star_add,qLift_add,Matrix.add_mulVec]
 map_smul' a q:=by
  change qLift (star (a • q))*ᵥ v=a • (qLift (star q)*ᵥ v)
  rw [Quaternion.star_smul,qLift_smul,Matrix.smul_mulVec]
lemma rightLin_axis_deriv (i:Fin 3)(q:H)(v:V32):
 rightLin v (frame i q)= -(J i*ᵥ rightLin v q):=by
 change qLift (star (q*axis i))*ᵥ v= -(J i*ᵥ (qLift (star q)*ᵥ v))
 rw [star_mul,actual_spin_quaternion,qLift_conj_axis,neg_mul,Matrix.neg_mulVec,←Matrix.mulVec_mulVec]
theorem right_seed_derivative(R:ℝ)(i:Fin 3)(q:H)(v:V32):
 fderiv ℝ (rightLin v) q (AdS5CFT4.SUSY.Cylinder.atRadius R true i q)=
 -R⁻¹ • (J i*ᵥ rightLin v q):=by
 have E: fderiv ℝ (rightLin v) q=(rightLin v).toContinuousLinearMap:=
  (rightLin v).toContinuousLinearMap.hasFDerivAt.fderiv
 rw [E]
 change rightLin v (R⁻¹ • frame i q)=_
 rw [map_smul,rightLin_axis_deriv,smul_neg,neg_smul]
lemma qLift_rot(a t:ℝ)(q:H):qLift q*rotor a t=rotor a t*qLift q:=by
 unfold rotor
 rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_one,one_mul,qLift_rotor]
lemma rightLin_wave(a t:ℝ)(q:H)(v:V32):
 wave a t (rightLin v q)=rightLin (wave a t v) q:=by
 change rotor a t*ᵥ (qLift (star q)*ᵥ v)=qLift (star q)*ᵥ (rotor a t*ᵥ v)
 rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,qLift_rot]
lemma rightLin_identity(v:V32):rightLin v (1:H)=v:=by
 change qLift (star (1:H))*ᵥ v=v
 rw [star_one,qLift_one,Matrix.one_mulVec]
#print axioms right_seed_derivative
#print axioms rightLin_wave
end AdS5CFT4.SUSY.IIBSpin.Cylinder

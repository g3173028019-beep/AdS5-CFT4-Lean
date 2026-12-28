import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
/-! Exact rank-one Schur complement of the inverse scalar
matrix on a tangent hyperplane, in arbitrary finite dimension.
The physical S5 internal tangent is obtained by the true
orthogonal frame (Y,V). In particular no determinant expansion
or assumed diagonal T is used. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators Matrix
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
abbrev PMat(ι:Type*):=Matrix ι ι ℝ
def qWarp (T:PMat ι)(y:ι→ℝ):ℝ:=y ⬝ᵥ T*ᵥy
def tangentQ(T:PMat ι)(y:ι→ℝ):PMat ι:=
    T-(qWarp T y)⁻¹•vecMulVec (T*ᵥy) (T*ᵥy)
def tiltP(T:PMat ι)(y:ι→ℝ):PMat ι:=
    1-(qWarp T y)⁻¹•vecMulVec (T*ᵥy) y

theorem actual_Q_normal_zero(T:PMat ι)(y:ι→ℝ)(h:qWarp T y≠0):tangentQ T y*ᵥy=0:=by
  unfold tangentQ
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec]
  rw [op_smul_eq_smul]
  rw [dotProduct_comm (T*ᵥy) y,show y ⬝ᵥ T*ᵥy=qWarp T y from rfl,
    smul_smul,inv_mul_cancel₀ h,one_smul,sub_self]

theorem actual_Q_symmetric(T:PMat ι)(hs:Tᵀ=T)(y:ι→ℝ): (tangentQ T y)ᵀ=tangentQ T y:=by
  unfold tangentQ
  rw [Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_vecMulVec,hs]

theorem actual_tangentQ_times_inverse(T:PMat ι)(hs:Tᵀ=T)(hn:T.det≠0)(y:ι→ℝ):
    tangentQ T y*T⁻¹=tiltP T y:=by
  unfold tangentQ tiltP
  have E:(T*ᵥy) ᵥ*T⁻¹=y:=by
    rw [←Matrix.vecMul_transpose,Matrix.vecMul_vecMul,hs,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.vecMul_one]
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),
    Matrix.vecMulVec_mul,E]

theorem actual_inverse_times_Q(T:PMat ι)(hs:Tᵀ=T)(hn:T.det≠0)(y:ι→ℝ):
    T⁻¹*tangentQ T y=(tiltP T y)ᵀ:=by
  have E:=congrArg Matrix.transpose (actual_tangentQ_times_inverse T hs hn y)
  simpa [Matrix.transpose_mul,actual_Q_symmetric T hs y,Matrix.transpose_nonsing_inv,hs] using E

theorem actual_tangent_frame_inverse(T:PMat ι)(hs:Tᵀ=T)(hn:T.det≠0)(y:ι→ℝ)
    (h:qWarp T y≠0)(V:Matrix ι κ ℝ)(ortho:Vᵀ*V=1)
    (proj:V*Vᵀ=1-vecMulVec y y)(tan:Vᵀ*ᵥy=0):
    (Vᵀ*T⁻¹*V)⁻¹=Vᵀ*tangentQ T y*V:=by
  let Q:=tangentQ T y
  have Qy:Q*ᵥy=0:=actual_Q_normal_zero T y h
  have Qs:Qᵀ=Q:=actual_Q_symmetric T hs y
  have yQ:y ᵥ*Q=0:=by rw [←Qs,Matrix.vecMul_transpose,Qy]
  have U:(vecMulVec y y)*Q=0:=by
    rw [Matrix.vecMulVec_mul,yQ,Matrix.vecMulVec_zero]
  have A:(V*Vᵀ)*Q=Q:=by rw [proj,Matrix.sub_mul,one_mul,U,sub_zero]
  have B:Vᵀ*(T⁻¹*Q)*V=1:=by
    rw [actual_inverse_times_Q T hs hn y]
    unfold tiltP
    rw [Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one,Matrix.transpose_vecMulVec,
      Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_vecMulVec,tan]
    rw [Matrix.zero_vecMulVec,smul_zero,sub_zero,Matrix.mul_one,ortho]
  apply Matrix.inv_eq_right_inv
  change (Vᵀ*T⁻¹*V)*(Vᵀ*Q*V)=1
  calc _=Vᵀ*T⁻¹*((V*Vᵀ)*Q)*V:=by simp only [Matrix.mul_assoc]
       _=1:=by rw [A,Matrix.mul_assoc Vᵀ T⁻¹ Q];exact B
#print axioms actual_Q_normal_zero
#print axioms actual_tangentQ_times_inverse
#print axioms actual_tangent_frame_inverse
end AdS5CFT4.Gauge.KKNonAbelian

import AdS4CFT3.RoundThreeFrame
/-! Independent right-invariant round S³ frame x↦i_a x,
as opposed to existing left-invariant x↦x i_a. Both are
positively oriented at the identity and yield opposite
Levi-Civita connection coefficients. No ABJM physics. -/
noncomputable section
namespace AdS5CFT4.SUSY.Cylinder
open AdS4CFT3.OneLoop.Frame Matrix Quaternion
open scoped Quaternion RealInnerProductSpace
def rightFrame(i:Fin 3)(q:H):H:=axis i*q
private theorem dot(q p:H):inner ℝ q p=
 q.re*p.re+q.imI*p.imI+q.imJ*p.imJ+q.imK*p.imK:=by
 rw [Quaternion.inner_def,Quaternion.re_mul];simp
theorem right_tangent(q:H)(i:Fin 3):inner ℝ q (rightFrame i q)=0:=by
 fin_cases i <;>simp [dot,rightFrame,axis,Quaternion.re_mul,Quaternion.imI_mul,
 Quaternion.imJ_mul,Quaternion.imK_mul] <;>ring
theorem right_orthogonal(q:H)(i j:Fin 3):
 inner ℝ (rightFrame i q) (rightFrame j q)=if i=j then Quaternion.normSq q else 0:=by
 rw [dot]
 fin_cases i <;>fin_cases j <;>simp [rightFrame,axis,Quaternion.re_mul,Quaternion.imI_mul,
 Quaternion.imJ_mul,Quaternion.imK_mul,Quaternion.normSq_def'] <;>ring
theorem right_orthonormal{q:H}(hq:‖q‖=1)(i j:Fin 3):
 inner ℝ (rightFrame i q) (rightFrame j q)=if i=j then 1 else 0:=by
 rw [right_orthogonal,Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
theorem right_deriv(i:Fin 3)(q v:H):fderiv ℝ (rightFrame i) q v=axis i*v:=by
 let f:=ContinuousLinearMap.mul ℝ H (axis i)
 have h:rightFrame i=f:=rfl
 rw [h,f.hasFDerivAt.fderiv];rfl
theorem right_ambient(i j:Fin 3)(q:H):
 fderiv ℝ (rightFrame j) q (rightFrame i q)=(if i=j then -q else 0)-
 ∑k:Fin 3,eps i j k • rightFrame k q:=by
 rw [right_deriv]
 fin_cases i <;>fin_cases j <;>simp [rightFrame,axis,eps,Fin.sum_univ_three,←mul_assoc] <;>
 ext <;>simp [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
theorem right_connection{q:H}(hq:‖q‖=1)(i j:Fin 3):
 tangentProjection q (fderiv ℝ (rightFrame j) q (rightFrame i q))=
 -(∑k:Fin 3,eps i j k • rightFrame k q):=by
 have hqq:inner ℝ q q=1:=by rw [Quaternion.inner_self,Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
 rw [right_ambient]
 fin_cases i <;>fin_cases j <;>simp [eps,Fin.sum_univ_three,tangentProjection,hqq,hq,right_tangent]
theorem right_at_identity(i:Fin 3):rightFrame i (1:H)=frame i (1:H):=by simp [rightFrame,frame]
#print axioms right_orthonormal
#print axioms right_connection
#print axioms right_at_identity
end AdS5CFT4.SUSY.Cylinder

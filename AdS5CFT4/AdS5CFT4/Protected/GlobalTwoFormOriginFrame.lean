import AdS5CFT4.Protected.GlobalTwoFormRadial
import Mathlib.Analysis.InnerProductSpace.Calculus
/-! The potentially singular round coframe combination near the
global center is actually a smooth Cartesian tensor. The covector
Theta(y)=<y i,dy> is linear in the quaternion coordinates; its
actual exterior derivative has constant components. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm
open AdS4CFT3.OneLoop.Frame
open Quaternion Real
open scoped Quaternion RealInnerProductSpace

def theta(q v:H):ℝ:=inner ℝ (frame 0 q) v
def dtheta(v w:H):ℝ:=theta v w-theta w v
lemma realDot(q p:H):inner ℝ q p=q.re*p.re+q.imI*p.imI+q.imJ*p.imJ+q.imK*p.imK:=by
 rw [Quaternion.inner_def,Quaternion.re_mul];simp
theorem theta_formula(q v:H):theta q v=
 -(q.imI)*v.re+q.re*v.imI+q.imK*v.imJ-q.imJ*v.imK:=by
 simp [theta,realDot,frame,axis,Quaternion.re_mul,Quaternion.imI_mul,
   Quaternion.imJ_mul,Quaternion.imK_mul];ring

theorem theta_actual_deriv(q v w:H):
 HasDerivAt (fun t:ℝ=>theta (q+t•w) v) (theta w v) 0:=by
 rw [show (fun t:ℝ=>theta (q+t•w) v)=fun t=>theta q v+t*theta w v by
    funext t;simp [theta_formula];ring]
 simpa using ((hasDerivAt_id (0:ℝ)).mul_const (theta w v)).const_add (theta q v)

lemma theta_scale(x y:ℝ)(q v:H):theta (x•q) (y•v)=x*y*theta q v:=by
 simp [theta_formula];ring
lemma dtheta_scale(x y:ℝ)(v w:H):dtheta (x•v) (y•w)=x*y*dtheta v w:=by
 unfold dtheta
 simp_rw [theta_scale];ring
lemma theta_radial(q:H):theta q q=0:=by rw [theta,real_inner_comm,frame_tangent]
lemma theta_angular(q:H)(hq:‖q‖=1)(i:Fin 3):theta q (frame i q)=if i=0 then 1 else 0:=by
 simpa [theta,eq_comm] using frame_orthonormal hq 0 i
theorem dtheta_radial(q:H)(hq:‖q‖=1)(i:Fin 3):
 dtheta q (frame i q)=if i=0 then 2 else 0:=by
 have H:Quaternion.normSq q=1:=by rw [Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
 rw [Quaternion.normSq_def'] at H
 fin_cases i <;>simp [dtheta,theta_formula,frame,axis,Quaternion.re_mul,Quaternion.imI_mul,
   Quaternion.imJ_mul,Quaternion.imK_mul] <;>nlinarith
theorem dtheta_angular(q:H)(hq:‖q‖=1)(i j:Fin 3):
 dtheta (frame i q) (frame j q)= -2*eps i j 0:=by
 have H:Quaternion.normSq q=1:=by rw [Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
 rw [Quaternion.normSq_def'] at H
 fin_cases i <;>fin_cases j <;>simp [dtheta,theta_formula,frame,axis,Quaternion.re_mul,Quaternion.imI_mul,
   Quaternion.imJ_mul,Quaternion.imK_mul,eps] <;>nlinarith

#print axioms theta_actual_deriv
#print axioms dtheta_radial
#print axioms dtheta_angular
end AdS5CFT4.Protected.GlobalTwoForm

import AdS5CFT4.Protected.GlobalTwoFormOriginSmooth
/-! Smooth Cartesian tensor seed for every body-frame axis.
The linear Cartesian covectors and their constant actual
exterior derivatives give the three round polar readouts. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm.CoexactOrigin
open AdS4CFT3.OneLoop.Frame
open AdS5CFT4.Protected.GlobalTwoForm (amp amp_smooth square_smooth norm_radius realDot)
open Quaternion Real
open scoped Quaternion RealInnerProductSpace

def theta(a:Fin 3)(q v:H):ℝ:=inner ℝ (frame a q) v
def dtheta(a:Fin 3)(v w:H):ℝ:=theta a v w-theta a w v

lemma scale(a:Fin 3)(x y:ℝ)(q v:H):theta a (x•q) (y•v)=x*y*theta a q v:=by
 unfold theta frame
 simp [smul_mul_assoc,real_inner_smul_left,real_inner_smul_right];ring
lemma dscale(a:Fin 3)(x y:ℝ)(v w:H):dtheta a (x•v) (y•w)=x*y*dtheta a v w:=by
 unfold dtheta;simp_rw [scale];ring
lemma radial(a:Fin 3)(q:H):theta a q q=0:=by rw [theta,real_inner_comm,frame_tangent]
lemma angular(a:Fin 3)(q:H)(hq:‖q‖=1)(i:Fin 3):theta a q (frame i q)=if i=a then 1 else 0:=by
 simpa [theta,eq_comm] using frame_orthonormal hq a i

theorem d_radial(a:Fin 3)(q:H)(hq:‖q‖=1)(i:Fin 3):
 dtheta a q (frame i q)=if i=a then 2 else 0:=by
 have T:Quaternion.normSq q=1:=by rw [Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
 rw [Quaternion.normSq_def'] at T
 rw [dtheta,angular a q hq i]
 fin_cases a <;>fin_cases i <;>simp [theta,realDot,frame,axis,Quaternion.re_mul,Quaternion.imI_mul,
  Quaternion.imJ_mul,Quaternion.imK_mul] <;>nlinarith

theorem d_angular(a:Fin 3)(q:H)(hq:‖q‖=1)(i j:Fin 3):
 dtheta a (frame i q) (frame j q)= -2*eps i j a:=by
 have T:Quaternion.normSq q=1:=by rw [Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
 rw [Quaternion.normSq_def'] at T
 fin_cases a <;>fin_cases i <;>fin_cases j <;>
  simp [dtheta,theta,realDot,frame,axis,Quaternion.re_mul,Quaternion.imI_mul,
   Quaternion.imJ_mul,Quaternion.imK_mul,eps] <;>nlinarith

def cartTime(a:Fin 3)(m:ℕ)(y v:H):ℝ:=amp m y*theta a y v
def cartSpace(a:Fin 3)(m:ℕ)(y v w:H):ℝ:=amp m y*
 (-dtheta a v w/2+(inner ℝ y v*theta a y w-inner ℝ y w*theta a y v)/(1+Quaternion.normSq y))

lemma theta_smooth(a:Fin 3)(v y:H):ContDiffAt ℝ ⊤ (fun q=>theta a q v) y:=by
 unfold theta frame
 change ContDiffAt ℝ ⊤ (fun q:H=>inner ℝ (((ContinuousLinearMap.mul ℝ H).flip (axis a)) q) v) y
 exact ((ContinuousLinearMap.mul ℝ H).flip (axis a)).contDiff.contDiffAt.inner ℝ contDiffAt_const
theorem smooth_time(a:Fin 3)(m:ℕ)(v y:H):ContDiffAt ℝ ⊤ (fun q=>cartTime a m q v) y:=
 (amp_smooth m y).mul (theta_smooth a v y)
theorem smooth_space(a:Fin 3)(m:ℕ)(v w y:H):ContDiffAt ℝ ⊤ (fun q=>cartSpace a m q v w) y:=by
 have I(v:H):ContDiffAt ℝ ⊤ (fun q:H=>inner ℝ q v) y:=contDiffAt_id.inner ℝ contDiffAt_const
 have J:0<1+Quaternion.normSq y:=by have Q:0≤Quaternion.normSq y:=Quaternion.normSq_nonneg;linarith
 unfold cartSpace
 exact (amp_smooth m y).mul (contDiffAt_const.add
  ((((I v).mul (theta_smooth a w y)).sub ((I w).mul (theta_smooth a v y))).div (square_smooth y) J.ne'))

theorem time_pullback(a:Fin 3)(m:ℕ)(r:ℝ)(q:H)(hq:‖q‖=1)(i:Fin 3):
 cartTime a m (r•q) (r•frame i q)=amp m (r•q)*r^2*(if i=a then 1 else 0):=by
 simp only [cartTime,scale,angular a q hq];ring

theorem radial_pullback(a:Fin 3)(m:ℕ)(r:ℝ)(R:0<r)(q:H)(hq:‖q‖=1)(i:Fin 3):
 cartSpace a m (r•q) q (r•frame i q)= -amp m (r•q)*r/(1+r^2)*(if i=a then 1 else 0):=by
 have A:=dscale a 1 r q (frame i q)
 have B:=scale a r 1 q q
 simp only [one_smul,one_mul,mul_one,d_radial a q hq i,radial a q] at A B
 have J:inner ℝ q q=1:=by rw [Quaternion.inner_self,Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
 unfold cartSpace
 rw [A,B,scale,angular a q hq,norm_radius r R q hq]
 simp [real_inner_smul_left,real_inner_smul_right,frame_tangent,J,hq]
 split_ifs <;>field_simp [show 1+r^2≠0 by positivity] <;>ring

theorem angular_pullback(a:Fin 3)(m:ℕ)(r:ℝ)(q:H)(hq:‖q‖=1)(i j:Fin 3):
 cartSpace a m (r•q) (r•frame i q) (r•frame j q)=amp m (r•q)*r^2*eps i j a:=by
 unfold cartSpace
 simp [dscale,d_angular a q hq,real_inner_smul_left,real_inner_smul_right,frame_tangent]
 ring

#print axioms smooth_space
#print axioms radial_pullback
#print axioms angular_pullback
end AdS5CFT4.Protected.GlobalTwoForm.CoexactOrigin

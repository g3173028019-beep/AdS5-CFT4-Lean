import AdS5CFT4.Protected.GlobalTwoFormOriginFrame
/-! Cartesian extension of the selected global mode. In spatial
Cartesian radius R=tanρ the angular/radial combination is
a smooth multiple of −dTheta/2+(<y,dy>∧Theta)/(1+|y|²),
with the true linear Cartesian covector Theta from the previous leaf.
This verifies regularity rather than inferring it from h∼ρ² alone. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm
open AdS4CFT3.OneLoop.Frame
open Quaternion Real
open scoped Quaternion RealInnerProductSpace

def amp(m:ℕ)(y:H):ℝ:=(sqrt (1+Quaternion.normSq y))⁻¹^(m+2)
def cartTime(m:ℕ)(y v:H):ℝ:=amp m y*theta y v
def cartSpace(m:ℕ)(y v w:H):ℝ:=amp m y*
 (-dtheta v w/2+(inner ℝ y v*theta y w-inner ℝ y w*theta y v)/(1+Quaternion.normSq y))

lemma square_smooth(y:H):ContDiffAt ℝ ⊤ (fun q:H=>1+Quaternion.normSq q) y:=by
 have S:ContDiffAt ℝ ⊤ (fun q:H=>‖q‖^2) y:=(contDiff_norm_sq ℝ).contDiffAt
 have C:ContDiffAt ℝ ⊤ (fun _:H=>(1:ℝ)) y:=contDiffAt_const
 simpa [Quaternion.normSq_eq_norm_mul_self,pow_two] using C.add S
theorem amp_smooth(m:ℕ)(y:H):ContDiffAt ℝ ⊤ (amp m) y:=by
 have H:0<1+Quaternion.normSq y:=by have Q:0≤Quaternion.normSq y:=Quaternion.normSq_nonneg;linarith
 unfold amp
 exact (((square_smooth y).sqrt H.ne').inv (sqrt_pos.mpr H).ne').pow _
lemma theta_smooth(v y:H):ContDiffAt ℝ ⊤ (fun q=>theta q v) y:=by
 unfold theta frame
 change ContDiffAt ℝ ⊤ (fun q:H=>inner ℝ (((ContinuousLinearMap.mul ℝ H).flip (axis 0)) q) v) y
 exact ((ContinuousLinearMap.mul ℝ H).flip (axis 0)).contDiff.contDiffAt.inner ℝ contDiffAt_const

theorem smooth_cartTime(m:ℕ)(v y:H):ContDiffAt ℝ ⊤ (fun q=>cartTime m q v) y:=
 (amp_smooth m y).mul (theta_smooth v y)
theorem smooth_cartSpace(m:ℕ)(v w y:H):ContDiffAt ℝ ⊤ (fun q=>cartSpace m q v w) y:=by
 have I(v:H):ContDiffAt ℝ ⊤ (fun q:H=>inner ℝ q v) y:=contDiffAt_id.inner ℝ contDiffAt_const
 have H:0<1+Quaternion.normSq y:=by have Q:0≤Quaternion.normSq y:=Quaternion.normSq_nonneg;linarith
 unfold cartSpace
 exact (amp_smooth m y).mul ((contDiffAt_const).add
   ((((I v).mul (theta_smooth w y)).sub ((I w).mul (theta_smooth v y))).div (square_smooth y) H.ne'))

lemma norm_radius(r:ℝ)(R:0<r)(q:H)(hq:‖q‖=1):Quaternion.normSq (r•q)=r^2:=by
 rw [Quaternion.normSq_eq_norm_mul_self,norm_smul,Real.norm_eq_abs,abs_of_pos R,hq,mul_one,pow_two]
theorem cart_time_pullback(m:ℕ)(r:ℝ)(q:H)(hq:‖q‖=1)(i:Fin 3):
 cartTime m (r•q) (r•frame i q)=amp m (r•q)*r^2*(if i=0 then 1 else 0):=by
 simp only [cartTime,theta_scale,theta_angular q hq]
 ring
theorem cart_radial_pullback(m:ℕ)(r:ℝ)(R:0<r)(q:H)(hq:‖q‖=1)(i:Fin 3):
 cartSpace m (r•q) q (r•frame i q)= -amp m (r•q)*r/(1+r^2)*(if i=0 then 1 else 0):=by
 have A:=dtheta_scale 1 r q (frame i q)
 have B:=theta_scale r 1 q q
 simp only [one_smul,one_mul,mul_one,dtheta_radial q hq i,theta_radial q] at A B
 have H:inner ℝ q q=1:=by rw [Quaternion.inner_self,Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
 unfold cartSpace
 rw [A,B,theta_scale,theta_angular q hq,norm_radius r R q hq]
 simp [real_inner_smul_left,real_inner_smul_right,frame_tangent,H,hq]
 split_ifs <;>field_simp [show 1+r^2≠0 by positivity] <;>ring

theorem cart_angular_pullback(m:ℕ)(r:ℝ)(q:H)(hq:‖q‖=1)(i j:Fin 3):
 cartSpace m (r•q) (r•frame i q) (r•frame j q)=
   amp m (r•q)*r^2*eps i j 0:=by
 unfold cartSpace
 simp [dtheta_scale,dtheta_angular q hq,real_inner_smul_left,real_inner_smul_right,frame_tangent]
 ring

#print axioms smooth_cartSpace
#print axioms cart_radial_pullback
#print axioms cart_angular_pullback
end AdS5CFT4.Protected.GlobalTwoForm

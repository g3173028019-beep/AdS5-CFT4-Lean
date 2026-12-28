import AdS5CFT4.SUSY.CylinderRightFrame
/-! Actual radius R round cylinder orthonormal geometry. Work
on the unit quaternion coordinates with spatial metric R²
times induced round metric; constant scaling keeps projected
ambient Levi-Civita derivative, but rescales each body frame. -/
noncomputable section
namespace AdS5CFT4.SUSY.Cylinder
open AdS4CFT3.OneLoop.Frame Matrix Quaternion
open scoped Quaternion RealInnerProductSpace
def body(l:Bool)(i:Fin 3)(q:H):H:=if l then frame i q else rightFrame i q
def frameSign(l:Bool):ℝ:=if l then 1 else -1
def atRadius(R:ℝ)(l:Bool)(i:Fin 3)(q:H):H:=R⁻¹ • body l i q
def spatialInner(R:ℝ)(u v:H):ℝ:=R^2*inner ℝ u v
lemma body_orthonormal(l:Bool){q:H}(hq:‖q‖=1)(i j:Fin 3):
 inner ℝ (body l i q) (body l j q)=if i=j then 1 else 0:=by
 cases l <;>simp [body,frame_orthonormal hq,right_orthonormal hq]
lemma body_tangent(l:Bool)(q:H)(i:Fin 3):inner ℝ q (body l i q)=0:=by
 cases l <;>simp [body,frame_tangent,right_tangent]
lemma body_connection(l:Bool){q:H}(hq:‖q‖=1)(i k:Fin 3):
 tangentProjection q (fderiv ℝ (body l k) q (body l i q))=
 frameSign l • (∑j:Fin 3,eps i k j • body l j q):=by
 cases l
 · change tangentProjection q (fderiv ℝ (rightFrame k) q (rightFrame i q))=(-1:ℝ) • (∑j:Fin 3,eps i k j • rightFrame j q)
   simpa using right_connection hq i k
 · change tangentProjection q (fderiv ℝ (frame k) q (frame i q))=(1:ℝ) • (∑j:Fin 3,eps i k j • frame j q)
   simpa using frame_connection hq i k
lemma projection_smul(q v:H)(a:ℝ):tangentProjection q (a • v)=a • tangentProjection q v:=by
 simp [tangentProjection,real_inner_smul_right,smul_sub,smul_smul,mul_comm]
theorem radius_orthonormal(R:ℝ)(h:R≠0)(l:Bool){q:H}(hq:‖q‖=1)(i j:Fin 3):
 spatialInner R (atRadius R l i q) (atRadius R l j q)=if i=j then 1 else 0:=by
 unfold spatialInner atRadius
 rw [real_inner_smul_left,real_inner_smul_right,body_orthonormal l hq]
 split_ifs <;>field_simp [h]
lemma radius_derivative(R:ℝ)(l:Bool)(q:H)(i k:Fin 3):
 fderiv ℝ (atRadius R l k) q (atRadius R l i q)=
 (R⁻¹)^2 • fderiv ℝ (body l k) q (body l i q):=by
 have F:atRadius R l k=R⁻¹ • body l k:=rfl
 rw [F,fderiv_const_smul_field]
 simp [atRadius,smul_smul,pow_two]
theorem radius_connection(R:ℝ)(h:R≠0)(l:Bool){q:H}(hq:‖q‖=1)(i k:Fin 3):
 tangentProjection q (fderiv ℝ (atRadius R l k) q (atRadius R l i q))=
 (frameSign l/R) • (∑j:Fin 3,eps i k j • atRadius R l j q):=by
 rw [radius_derivative,projection_smul,body_connection l hq]
 simp only [atRadius,smul_smul,Finset.smul_sum]
 apply Finset.sum_congr rfl
 intro j hj
 congr 1
 rw [div_eq_mul_inv,pow_two]
 ring
theorem radius_omega(R:ℝ)(h:R≠0)(l:Bool){q:H}(hq:‖q‖=1)(i j k:Fin 3):
 spatialInner R (atRadius R l j q)
  (tangentProjection q (fderiv ℝ (atRadius R l k) q (atRadius R l i q)))=
 frameSign l/R*eps i k j:=by
 rw [radius_connection R h l hq]
 have H:∀z:Fin 3,spatialInner R (atRadius R l j q) (atRadius R l z q)=if j=z then 1 else 0:=
   radius_orthonormal R h l hq j
 unfold spatialInner at H ⊢
 rw [real_inner_smul_right,inner_sum]
 simp_rw [real_inner_smul_right]
 rw [mul_left_comm,Finset.mul_sum]
 simp_rw [←mul_assoc,mul_comm (R^2),mul_assoc]
 simp_rw [H]
 simp
#print axioms radius_orthonormal
#print axioms radius_connection
#print axioms radius_omega
end AdS5CFT4.SUSY.Cylinder

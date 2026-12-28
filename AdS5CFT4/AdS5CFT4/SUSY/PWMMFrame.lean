import AdS5CFT4.SUSY.CylinderRadiusFrame
/-! SU(2) right-invariant truncation on the genuine round S³ radius R.
The right-invariant physical spatial frame is E_i(q)=e_i q/R,
so its Lie bracket has the NEGATIVE orientation.  The dual forms
are independently measured by the round metric; these are the
forms in which right-invariant coefficients are spatial constants.
Kim--Klose--Plefka, hep-th/0306054, §2. -/
noncomputable section
open Quaternion Matrix BigOperators
open scoped Quaternion RealInnerProductSpace
namespace AdS5CFT4.SUSY.PWMM
open AdS4CFT3.OneLoop.Frame Cylinder
def E(R:ℝ)(i:Fin 3)(q:H):H:=atRadius R false i q
def θ(R:ℝ)(i:Fin 3)(q v:H):ℝ:=spatialInner R (E R i q) v
lemma frame_mul(R:ℝ)(i:Fin 3)(q p:H):E R i (q*p)=E R i q*p:=by
 simp [E,atRadius,body,rightFrame,mul_assoc,smul_mul_assoc]
lemma metric_right(R:ℝ)(u v p:H)(hp:‖p‖=1):
 spatialInner R (u*p) (v*p)=spatialInner R u v:=by
 have P:Quaternion.normSq p=1:=by rw [Quaternion.normSq_eq_norm_mul_self,hp,one_mul]
 unfold spatialInner
 have S:p*star p=1:=by rw [Quaternion.self_mul_star,P];simp
 congr 1
 rw [Quaternion.inner_def,Quaternion.inner_def,star_mul,mul_assoc,←mul_assoc p (star p),S,one_mul]
theorem actual_right_invariance(R:ℝ)(i:Fin 3)(q v p:H)(hp:‖p‖=1):
 θ R i (q*p) (v*p)=θ R i q v:=by
 unfold θ
 rw [frame_mul,metric_right R _ _ _ hp]
theorem dual(R:ℝ)(hr:R≠0)(i j:Fin 3){q:H}(hq:‖q‖=1):
 θ R i q (E R j q)=if i=j then 1 else 0:=radius_orthonormal R hr false hq i j
theorem actual_lie_bracket(R:ℝ)(i j:Fin 3)(q:H):
 VectorField.lieBracket ℝ (E R i) (E R j) q=
 ∑k:Fin 3,((-2/R)*eps i j k) • E R k q:=by
 unfold E VectorField.lieBracket
 rw [radius_derivative,radius_derivative]
 change (R⁻¹)^2 • fderiv ℝ (rightFrame j) q (rightFrame i q)-
  (R⁻¹)^2 • fderiv ℝ (rightFrame i) q (rightFrame j q)=
  ∑k:Fin 3,((-2/R)*eps i j k) • (R⁻¹ • rightFrame k q)
 rw [right_ambient,right_ambient]
 simp only [Fin.sum_univ_three]
 fin_cases i <;> fin_cases j <;> simp [eps,smul_sub,smul_add,smul_smul,div_eq_mul_inv,pow_two] <;> module
lemma θ_add(R:ℝ)(i:Fin 3)(q v w:H):θ R i q (v+w)=θ R i q v+θ R i q w:=by
 simp [θ,spatialInner,inner_add_right,mul_add]
lemma θ_smul(R a:ℝ)(i:Fin 3)(q v:H):θ R i q (a • v)=a*θ R i q v:=by
 simp [θ,spatialInner,real_inner_smul_right];ring
/-- Literal exterior derivative in the measured non-coordinate frame.
The first two derivatives vanish because θ(E) is the constant dual pairing
on the round sphere. This last (bracket) term is evaluated, not stipulated. -/
def bracketPart(R:ℝ)(k i j:Fin 3)(q:H):ℝ:=
 -θ R k q (VectorField.lieBracket ℝ (E R i) (E R j) q)
theorem actual_exterior(R:ℝ)(hr:R≠0)(k i j:Fin 3){q:H}(hq:‖q‖=1):
 bracketPart R k i j q=(2/R)*eps i j k:=by
 unfold bracketPart
 rw [actual_lie_bracket,Fin.sum_univ_three,θ_add,θ_add]
 simp only [θ_smul,dual R hr _ _ hq]
 fin_cases k <;> simp <;> ring
/-- True round divergence of each invariant tangent frame is zero. -/
theorem frame_divergence(R:ℝ)(hr:R≠0)(i:Fin 3){q:H}(hq:‖q‖=1):
 (∑j:Fin 3,spatialInner R (E R j q) (tangentProjection q
 (fderiv ℝ (E R i) q (E R j q))))=0:=by
 change (∑j:Fin 3,spatialInner R (atRadius R false j q) (tangentProjection q
 (fderiv ℝ (atRadius R false i) q (atRadius R false j q))))=0
 simp_rw [radius_omega R hr false hq]
 fin_cases i <;>norm_num [frameSign,eps,Fin.sum_univ_three]
#print axioms actual_right_invariance
#print axioms actual_lie_bracket
#print axioms actual_exterior
#print axioms frame_divergence
end AdS5CFT4.SUSY.PWMM

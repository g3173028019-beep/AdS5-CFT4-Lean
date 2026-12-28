import AdS5CFT4.SUSY.PWMMFrame
/-! Ambient Fréchet derivative of the actual radius-R dual form.
This verifies dθ using honest derivatives of θ(q,v), independently of
the constant-component non-coordinate exterior derivative formula. -/
noncomputable section
open Quaternion Matrix BigOperators
open scoped Quaternion RealInnerProductSpace
namespace AdS5CFT4.SUSY.PWMM
open AdS4CFT3.OneLoop.Frame Cylinder
def frameLin(R:ℝ)(i:Fin 3):H→ₗ[ℝ]H where
 toFun:=E R i
 map_add' q p:=by simp [E,atRadius,body,rightFrame,mul_add,smul_add]
 map_smul' a q:=by
  simp [E,atRadius,body,rightFrame,mul_smul_comm,smul_smul,mul_comm]
lemma frame_deriv(R:ℝ)(i:Fin 3)(q v:H):
 fderiv ℝ (E R i) q v=E R i v:=by
 exact congrArg (fun f:H→L[ℝ]H=>f v) (frameLin R i).toContinuousLinearMap.hasFDerivAt.fderiv
def θLin(R:ℝ)(i:Fin 3)(v:H):H→ₗ[ℝ]ℝ where
 toFun q:=θ R i q v
 map_add' q p:=by
  unfold θ spatialInner
  change R^2*inner ℝ (frameLin R i (q+p)) v=_
  rw [map_add,inner_add_left,mul_add];rfl
 map_smul' a q:=by
  unfold θ spatialInner
  change R^2*inner ℝ (frameLin R i (a • q)) v=_
  rw [map_smul,real_inner_smul_left];change R^2*(a*inner ℝ (E R i q) v)=a*(R^2*inner ℝ (E R i q) v);ring
lemma θ_qderiv(R:ℝ)(i:Fin 3)(q u v:H):
 fderiv ℝ (fun x=>θ R i x v) q u=θ R i u v:=by
 exact congrArg (fun f:H→L[ℝ]ℝ=>f u) (θLin R i v).toContinuousLinearMap.hasFDerivAt.fderiv
lemma remove_projection(R:ℝ)(j:Fin 3)(q v:H):
 spatialInner R (E R j q) (tangentProjection q v)=spatialInner R (E R j q) v:=by
 have T:inner ℝ (E R j q) q=0:=by
  rw [real_inner_comm]
  simp [E,atRadius,real_inner_smul_right,body_tangent]
 simp [spatialInner,tangentProjection,inner_sub_right,real_inner_smul_right,T]
theorem actual_derivative_component(R:ℝ)(hr:R≠0)(k i j:Fin 3){q:H}(hq:‖q‖=1):
 fderiv ℝ (fun x=>θ R k x (E R j q)) q (E R i q)=(-1/R)*eps i k j:=by
 rw [θ_qderiv,θ,←frame_deriv R k q (E R i q),spatialInner]
 -- exchange inner slots and read the independently verified connection
 rw [real_inner_comm]
 change spatialInner R (E R j q) (fderiv ℝ (E R k) q (E R i q))=_
 rw [←remove_projection R j q]
 exact radius_omega R hr false hq i j k
theorem actual_dθ(R:ℝ)(hr:R≠0)(k i j:Fin 3){q:H}(hq:‖q‖=1):
 fderiv ℝ (fun x=>θ R k x (E R j q)) q (E R i q)-
 fderiv ℝ (fun x=>θ R k x (E R i q)) q (E R j q)=
 bracketPart R k i j q:=by
 rw [actual_derivative_component R hr _ _ _ hq,actual_derivative_component R hr _ _ _ hq,actual_exterior R hr _ _ _ hq]
 fin_cases k <;>fin_cases i <;>fin_cases j <;>norm_num [eps] <;>ring
#print axioms θ_qderiv
#print axioms actual_dθ
end AdS5CFT4.SUSY.PWMM

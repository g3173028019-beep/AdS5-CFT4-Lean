import AdS5CFT4.Gauge.KKNonAbelianKoszul
import Mathlib.LinearAlgebra.Matrix.Block
/-! Complete tangent-frame resolution from a square orthogonal
six-frame whose first vector is Y. The horizontal lift frame
has unit lower-triangular Jacobian; the actual metric determinant
and volume are independent of the noncommuting gauge field. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

abbrev T:=Fin 5
def fullFrame(y:Vec)(V:T→Vec):Mat:=fun a i=>Fin.cases y V i a
def orthFrame(y:Vec)(V:T→Vec):Prop:=(fullFrame y V)ᵀ*fullFrame y V=1

theorem actual_frame_component(y:Vec)(V:T→Vec)(w:Vec)(i:I):
    ((fullFrame y V)ᵀ*ᵥw) i=dot (Fin.cases y V i) w:=by
  unfold Matrix.mulVec dotProduct dot fullFrame
  rfl

theorem full_Parseval(y:Vec)(V:T→Vec)(h:orthFrame y V)(w:Vec):
    (∑i:I,(dot (Fin.cases y V i) w)^2)=dot w w:=by
  let O:=fullFrame y V
  have E:O*Oᵀ=1:=mul_eq_one_comm.mp h
  have A:dot (Oᵀ*ᵥw) (Oᵀ*ᵥw)=dot w w:=by
    change (Oᵀ*ᵥw) ⬝ᵥ (Oᵀ*ᵥw)=w ⬝ᵥ w
    rw [Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,E,Matrix.one_mulVec]
  unfold dot at A
  simp_rw [O,actual_frame_component] at A
  simpa [pow_two,dot] using A

theorem actual_tangent_Parseval(y:Vec)(V:T→Vec)(h:orthFrame y V)(w:Vec)(hw:tangent y w):
    (∑i:T,(dot (V i) w)^2)=dot w w:=by
  have A:=full_Parseval y V h w
  rw [Fin.sum_univ_succ] at A
  change (dot y w)^2+(∑i:T,(dot (V i) w)^2)=dot w w at A
  unfold tangent at hw
  rw [hw] at A
  simpa using A

theorem actual_tangent_frame(y:Vec)(V:T→Vec)(h:orthFrame y V)(i:T):tangent y (V i):=by
  have H:=congrFun (congrFun h (0:I)) i.succ
  unfold tangent dot
  change (∑a:I,y a*V i a)=(1:Mat) 0 i.succ at H
  rw [H]
  simp [Matrix.one_apply,Ne.symm (Fin.succ_ne_zero i)]

abbrev Total:=X⊕T
abbrev TotalMat:=Matrix Total Total ℝ
def gaugeMatrix(B:Conn)(y:Vec)(V:T→Vec):Matrix T X ℝ:=fun i μ=>dot (V i) (action (B μ) y)
def triangular(C:Matrix T X ℝ):TotalMat:=Matrix.fromBlocks 1 0 C 1
def adaptedMetric(g:BMat)(L:ℝ):TotalMat:=Matrix.fromBlocks g 0 0 ((L^2) • (1:Matrix T T ℝ))
def coordinateMetric(g:BMat)(C:Matrix T X ℝ)(L:ℝ):TotalMat:=
    (triangular C)ᵀ*adaptedMetric g L*triangular C

theorem triangular_det(C:Matrix T X ℝ):(triangular C).det=1:=by
  rw [triangular,Matrix.det_fromBlocks_zero₁₂]
  simp
theorem adaptedMetric_det(g:BMat)(L:ℝ):(adaptedMetric g L).det=g.det*L^10:=by
  rw [adaptedMetric,Matrix.det_fromBlocks_zero₁₂,Matrix.det_smul]
  simp only [T,Fintype.card_fin,Matrix.det_one,mul_one]
  congr 1
  ring
theorem actual_bundle_det(g:BMat)(C:Matrix T X ℝ)(L:ℝ):
    (coordinateMetric g C L).det=g.det*L^10:=by
  unfold coordinateMetric
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,triangular_det,adaptedMetric_det]
  ring

theorem actual_bundle_volume(g:BMat)(C:Matrix T X ℝ){L:ℝ}(hL:0<L):
    Real.sqrt |(coordinateMetric g C L).det|=L^5*Real.sqrt |g.det|:=by
  rw [actual_bundle_det,abs_mul,abs_of_nonneg (pow_nonneg hL.le _),Real.sqrt_mul (abs_nonneg _)]
  rw [show L^10=(L^5)^2 by ring,Real.sqrt_sq (pow_nonneg hL.le _)]
  ring
#print axioms actual_tangent_Parseval
#print axioms actual_tangent_frame
#print axioms actual_bundle_det
#print axioms actual_bundle_volume
end AdS5CFT4.Gauge.KKNonAbelian

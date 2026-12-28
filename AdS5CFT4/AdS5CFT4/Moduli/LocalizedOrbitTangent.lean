import AdS5CFT4.Moduli.LocalizedOrderDecomp
import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-! Exact tangent directions of the geometric SO(6)/SO(5) point orbit.
A product of two genuine Householder reflections provides smooth
orientation-preserving rotations realizing every transverse direction.
No localized IIB solution, linearized IIB zero-mode normalizability or
CFT Goldstone-pole existence is presumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
open Matrix
open scoped BigOperators Matrix

def northLabel:Six:=Sum.inl 0
def orbitPoint(M:Mat6):Vec6:=fun i=>M i northLabel
def transverseVector(v:Vec5):Vec6:=assembleVector (0,v)
def house(u:Vec6):Mat6:=1+(-2/(u⬝ᵥu))•vecMulVec u u

theorem house_symm(u:Vec6):(house u)ᵀ=house u:=by
  simp [house]
theorem house_involution {u:Vec6}(h:u⬝ᵥu≠0):house u*house u=1:=by
  unfold house
  simp only [add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
    smul_mul_assoc,mul_smul_comm,vecMulVec_mul_vecMulVec,vecMulVec_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
  field_simp [h]
  ring
theorem house_det {u:Vec6}(h:u⬝ᵥu≠0):(house u).det= -1:=by
  unfold house
  rw [←smul_vecMulVec,vecMulVec_eq (ι:=Unit),det_one_add_replicateCol_mul_replicateRow,dotProduct_smul]
  change 1+(-2/(u⬝ᵥu))*(u⬝ᵥu)= -1
  field_simp [h]
  ring
theorem double_house_rotation {u v:Vec6}(hu:u⬝ᵥu≠0)(hv:v⬝ᵥv≠0):rotation (house u*house v):=by
  constructor
  · rw [transpose_mul,house_symm,house_symm,←Matrix.mul_assoc,Matrix.mul_assoc (house v),
      house_involution hu,Matrix.mul_one,house_involution hv]
  · rw [det_mul,house_det hu,house_det hv];norm_num

def curveNormal(v:Vec5)(t:ℝ):Vec6:=north+(t/2)•transverseVector v
def transverseNormSq(v:Vec5):ℝ:=∑i,v i^2
theorem transverseNormSq_nonneg(v:Vec5):0≤transverseNormSq v:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
theorem north_norm:north⬝ᵥnorth=1:=by simp [dotProduct,north,Fintype.sum_sum_type]
theorem curveNormal_sq(v:Vec5)(t:ℝ):
    curveNormal v t⬝ᵥcurveNormal v t=1+(t/2)^2*transverseNormSq v:=by
  simp [curveNormal,dotProduct,north,transverseVector,assembleVector,Fintype.sum_sum_type,
    transverseNormSq,mul_pow,Finset.mul_sum,←pow_two]
theorem curveNormal_sq_pos(v:Vec5)(t:ℝ):0<curveNormal v t⬝ᵥcurveNormal v t:=by
  rw [curveNormal_sq];positivity [transverseNormSq_nonneg v]
def orbitCurve(v:Vec5)(t:ℝ):Mat6:=house (curveNormal v t)*house north
theorem orbitCurve_rotation(v:Vec5)(t:ℝ):rotation (orbitCurve v t):=
  double_house_rotation (curveNormal_sq_pos v t).ne' (by rw [north_norm];norm_num)
theorem orbitCurve_start(v:Vec5):orbitCurve v 0=1:=by
  have e:curveNormal v 0=north:=by simp [curveNormal]
  unfold orbitCurve
  rw [e,house_involution (by rw [north_norm];norm_num)]
theorem house_north_mulVec:house north*ᵥnorth= -north:=by
  rw [house,north_norm,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,vecMulVec_mulVec,north_norm]
  ext i
  simp
  ring
theorem dot_north_normal(v:Vec5)(t:ℝ):curveNormal v t⬝ᵥnorth=1:=by
  simp [curveNormal,dotProduct,north,transverseVector,assembleVector,Fintype.sum_sum_type]
theorem column_eq_mulVec(M:Mat6):orbitPoint M=M*ᵥnorth:=by
  funext i
  simp [orbitPoint,northLabel,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,north]
theorem orbitCurve_point(v:Vec5)(t:ℝ)(i:Six):
    orbitPoint (orbitCurve v t) i= -north i+
      (2*curveNormal v t i)/(1+(t/2)^2*transverseNormSq v):=by
  rw [column_eq_mulVec,orbitCurve,←Matrix.mulVec_mulVec,house_north_mulVec,
    Matrix.mulVec_neg]
  unfold house
  rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,vecMulVec_mulVec,
    dot_north_normal,curveNormal_sq]
  simp only [Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul, MulOpposite.op_one, one_smul, one_mul]
  ring

theorem orbitCurve_jet(v:Vec5)(i:Six):
    HasDerivAt (fun t=>orbitPoint (orbitCurve v t) i) (transverseVector v i) 0:=by
  have g:HasDerivAt (fun t:ℝ=>1+(t/2)^2*transverseNormSq v) 0 0:=by
    convert (((((hasDerivAt_id (0:ℝ)).div_const 2).pow 2).mul_const
      (transverseNormSq v)).const_add 1) using 1 <;>norm_num
  have f:HasDerivAt (fun t:ℝ=>2*(north i+(t/2)*transverseVector v i))
      (transverseVector v i) 0:=by
    convert (((((hasDerivAt_id (0:ℝ)).div_const 2).mul_const
      (transverseVector v i)).const_add (north i)).const_mul 2) using 1 <;>norm_num <;>ring
  have d:HasDerivAt (fun t:ℝ=> -north i+
      (2*(north i+(t/2)*transverseVector v i))/(1+(t/2)^2*transverseNormSq v))
      (transverseVector v i) 0:=by
    convert ((f.div g (by norm_num)).const_add (-north i)) using 1 <;>norm_num
  have eq:(fun t:ℝ=>orbitPoint (orbitCurve v t) i)=(fun t:ℝ=> -north i+
      (2*(north i+(t/2)*transverseVector v i))/(1+(t/2)^2*transverseNormSq v)):=by
    funext t;rw [orbitCurve_point];rfl
  rw [eq];exact d

theorem orbitPoint_unit {M:Mat6}(h:rotation M):
    ∑i:Six,orbitPoint M i^2=1:=by
  have e:=congrArg (fun P:Mat6=>P northLabel northLabel) h.1
  simpa [orbitPoint,Matrix.mul_apply,pow_two] using e

theorem all_orbit_tangents_transverse
    (R:ℝ→Mat6)(a:Vec6)(rot:∀t,rotation (R t))(start:R 0=1)
    (jet:∀i,HasDerivAt (fun t=>orbitPoint (R t) i) (a i) 0):
    a northLabel=0:=by
  have h:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>(jet i).pow 2)
  have eq:(fun t:ℝ=>∑i:Six,orbitPoint (R t) i^2)=(fun _=>1):=by
    funext t;exact orbitPoint_unit (rot t)
  change HasDerivAt (fun t:ℝ=>∑i:Six,orbitPoint (R t) i^2) _ 0 at h
  rw [eq] at h
  have e:=h.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  rw [start] at e
  simp [orbitPoint,northLabel,Matrix.one_apply,Fintype.sum_sum_type] at e
  simpa [northLabel] using e

theorem exact_orbit_tangent_space(a:Vec6):
    (∃R:ℝ→Mat6,(∀t,rotation (R t))∧R 0=1∧
      ∀i,HasDerivAt (fun t=>orbitPoint (R t) i) (a i) 0)↔a northLabel=0:=by
  constructor
  · rintro ⟨R,r,s,j⟩;exact all_orbit_tangents_transverse R a r s j
  · intro h
    let v:Vec5:=fun i=>a (Sum.inr i)
    have eq:transverseVector v=a:=by
      funext i
      rcases i with i|i
      · fin_cases i;exact h.symm
      · rfl
    refine ⟨orbitCurve v,orbitCurve_rotation v,orbitCurve_start v,?_⟩
    intro i
    simpa [eq] using orbitCurve_jet v i
#print axioms exact_orbit_tangent_space
end AdS5CFT4.Moduli.Localized

import AdS5CFT4.Moduli.TenRTWarpedArea
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-! Arbitrary nonsingular baseline matrix rank-one area determinant,
used for a non-diagonal internal metric. The exterior/internal blocks
will be contracted separately; no diagonalization of the physical
scalar matrix is assumed. -/
noncomputable section
namespace AdS5CFT4.Moduli.TenRT.Warped
open Matrix Finset Real
open scoped Matrix BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def rankCol(p:ι→ℝ):Matrix ι (Fin 1) ℝ:=fun i _=>p i
def rankRow(p:ι→ℝ)(c:ℝ):Matrix (Fin 1) ι ℝ:=fun _ j=>c*p j

theorem rankOuter(p:ι→ℝ)(c:ℝ):
    rankCol p*rankRow p c=c • Matrix.vecMulVec p p:=by
  ext i j
  simp [rankCol,rankRow,Matrix.mul_apply,Fin.sum_univ_one,Matrix.vecMulVec_apply]
  ring

theorem rank_factor_full(D J:Matrix ι ι ℝ)(pj:D*J=1)(p:ι→ℝ)(c:ℝ):
    D+c • Matrix.vecMulVec p p=D*(1+(J*rankCol p)*rankRow p c):=by
  rw [←rankOuter]
  calc _=D*1+(D*J)*(rankCol p*rankRow p c):=by rw [pj,mul_one,one_mul]
       _=_:=by simp only [mul_add,Matrix.mul_assoc,mul_one]

theorem rank_det_full(D J:Matrix ι ι ℝ)(pj:D*J=1)(p:ι→ℝ)(c:ℝ):
    (D+c • Matrix.vecMulVec p p).det=D.det*(1+c*dotProduct p (J.mulVec p)):=by
  rw [rank_factor_full D J pj,Matrix.det_mul,Matrix.det_one_add_mul_comm,Matrix.det_fin_one]
  congr 1
  simp only [Matrix.add_apply,Matrix.one_apply,ite_true,Matrix.mul_apply,rankCol,rankRow,dotProduct,Matrix.mulVec]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem inverse_positive (K:Matrix ι ι ℝ)(hK:IsUnit K.det)
    (positive:∀v:ι→ℝ,v≠0→0<dotProduct v (K.mulVec v))(q:ι→ℝ):
    0≤dotProduct q (K⁻¹.mulVec q):=by
  let w:=K⁻¹.mulVec q
  have Eq:K.mulVec w=q:=by
    unfold w
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hK,Matrix.one_mulVec]
  change 0≤dotProduct q w
  by_cases z:w=0
  · rw [z];simp
  · rw [←Eq,dotProduct_comm]
    exact (positive w z).le

theorem rank_det_solution(D:Matrix ι ι ℝ)(p w:ι→ℝ)(c:ℝ)(hw:D.mulVec w=p):
    (D+c • Matrix.vecMulVec p p).det=D.det*(1+c*dotProduct p w):=by
  have col:D*rankCol w=rankCol p:=by
    ext i j
    exact congrFun hw i
  have h:D+c • Matrix.vecMulVec p p=D*(1+rankCol w*rankRow p c):=by
    rw [←rankOuter,mul_add,mul_one,←Matrix.mul_assoc,col]
  rw [h,Matrix.det_mul,Matrix.det_one_add_mul_comm,Matrix.det_fin_one]
  congr 1
  simp only [Matrix.add_apply,Matrix.one_apply,ite_true,Matrix.mul_apply,rankCol,rankRow,dotProduct]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

#print axioms rank_det_solution

#print axioms rank_det_full
#print axioms inverse_positive
end AdS5CFT4.Moduli.TenRT.Warped

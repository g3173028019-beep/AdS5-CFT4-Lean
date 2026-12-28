import AdS5CFT4.Perturbative.MHVDoubleBoxTripleSew
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
/-! The genuine single-flavor six-dimensional Berezin determinant
of the three sewn MHV vertices. Add successive supercharge column
pairs by a unit block-upper-triangular change of basis. The resulting
block-lower-triangular matrix has the two internal angle matrices
and the original external negative-helicity angle matrix on the
diagonal. No fermionic component or intermediate state omitted. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleBoxSew
open Matrix MHVCut OrderDual

def prefixMat : Matrix S S ℂ := fun i j => if i.1≤j.1 ∧ i.2=j.2 then 1 else 0
def diagonal (A : Matrix S S ℂ) (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => A (k,i) (k,j)
def fiber (k : Fin 3) : Fin 2 ≃ {i : S // i.1=k} where
  toFun i := ⟨(k,i),rfl⟩
  invFun i := i.val.2
  left_inv _ := rfl
  right_inv i := by
    apply Subtype.ext
    exact Prod.ext i.property.symm rfl

theorem det_diag_upper (A : Matrix S S ℂ) (h : A.BlockTriangular Prod.fst) :
    A.det = ∏ k : Fin 3,(diagonal A k).det := by
  rw [h.det_fintype]
  apply Finset.prod_congr rfl
  intro k _
  rw [← Matrix.det_submatrix_equiv_self (fiber k)]
  rfl

theorem det_diag_lower (A : Matrix S S ℂ)
    (h : A.BlockTriangular (fun i => toDual i.1)) :
    A.det = ∏ k : Fin 3,(diagonal A k).det := by
  rw [h.det_fintype]
  refine Fintype.prod_equiv (toDual : Fin 3 ≃ (Fin 3)ᵒᵈ).symm _ _ ?_
  intro k
  change (A.toSquareBlock Prod.fst (ofDual k)).det = (diagonal A (ofDual k)).det
  rw [←Matrix.det_submatrix_equiv_self (fiber (ofDual k))]
  rfl

theorem prefix_det : prefixMat.det=1 := by
  have T:prefixMat.BlockTriangular (Prod.fst : S → Fin 3) := by
    intro i j h
    simp [prefixMat,not_le_of_gt h]
  rw [det_diag_upper prefixMat T]
  have D (k : Fin 3):diagonal prefixMat k=1 := by
    ext i j
    simp [diagonal,prefixMat,Matrix.one_apply]
  simp [D]

def reduced (x z a b c d : W) : Matrix S S ℂ := fun i j =>
  if i.1=0 then
    if j.1=0 then -(![a,b] i.2 j.2) else 0
  else if i.1=1 then
    if j.1=1 then -(![c,d] i.2 j.2) else 0
  else
    if j.1=2 then ![x,z] i.2 j.2
    else if i.2=0 then x j.2 else 0

theorem actual_column_reduction (x y z w a b c d : W) :
    B x y z w a b c d * prefixMat = reduced x z a b c d := by
  ext ii jj
  rcases ii with ⟨i,α⟩
  rcases jj with ⟨j,β⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  fin_cases i <;> fin_cases j <;> fin_cases α <;> fin_cases β <;>
    simp [Fin.sum_univ_succ,B,prefixMat,reduced,trees,pick,leftTree,midTree,rightTree,
      Pi.neg_apply]

theorem reduced_lower (x z a b c d : W) :
    (reduced x z a b c d).BlockTriangular (fun i=>toDual i.1) := by
  intro i j h
  rcases i with ⟨i,α⟩
  rcases j with ⟨j,β⟩
  change i<j at h
  fin_cases i <;> fin_cases j <;> simp_all [reduced]

theorem reduced_det (x z a b c d : W) :
    (reduced x z a b c d).det = angle a b * angle c d * angle x z := by
  rw [det_diag_lower _ (reduced_lower _ _ _ _ _ _)]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two,mul_one]
  simp [diagonal,reduced,Matrix.det_fin_two,angle]
  ring

theorem actual_single_flavor (x y z w a b c d : W) :
    (B x y z w a b c d).det=angle a b * angle c d * angle x z := by
  have E:=congrArg Matrix.det (actual_column_reduction x y z w a b c d)
  rw [Matrix.det_mul,prefix_det,mul_one,reduced_det] at E
  exact E

theorem actual_three_tree_state_sum (x y z w a b c d : W) :
    coefficient x y z w a b c d=(angle a b)^4*(angle c d)^4*(angle x z)^4 := by
  rw [coefficient_blocks,actual_single_flavor]
  ring

end AdS5CFT4.Perturbative.DoubleBoxSew
#print axioms AdS5CFT4.Perturbative.DoubleBoxSew.actual_single_flavor
#print axioms AdS5CFT4.Perturbative.DoubleBoxSew.actual_three_tree_state_sum

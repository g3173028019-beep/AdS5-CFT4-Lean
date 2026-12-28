import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Derivative
/-! Jacobi identity for the actual polynomial characteristic matrix.
Works over rings with nilpotents, as required by a fermionic exterior
algebra's even subalgebra. No diagonalization over a field. -/
noncomputable section
namespace AdS5CFT4.SUSY.ExteriorNewton
open Matrix Polynomial Finset
open scoped Classical BigOperators
variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

theorem derivative_charmatrix_entry (A : Matrix n n R) (i j : n) :
  derivative (charmatrix A i j) = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j; simp
  · rw [charmatrix_apply_ne _ _ _ h]; simp [h]

lemma adj_diagonal_col (A : Matrix n n R[X]) (i : n) :
  A.adjugate i i = (A.updateCol i (Pi.single i 1)).det := by
  have h : A.adjugate i i = Aᵀ.adjugate i i := by
    have H := congrArg (fun M : Matrix n n R[X] => M i i) (adjugate_transpose A)
    exact H
  rw [h, adjugate_def, Matrix.of_apply, cramer_apply, transpose_transpose]

lemma prod_updated (A : Matrix n n R[X]) (s : Equiv.Perm n) (i : n) :
  (∏ j : n, A.updateCol i (Pi.single i 1) (s j) j) =
    (∏ j ∈ (univ.erase i), A (s j) j) * (if s i=i then 1 else 0) := by
  rw [← mul_prod_erase _ _ (mem_univ i), mul_comm]
  congr 1
  · apply prod_congr rfl
    intro j hj
    simp [Matrix.updateCol, (mem_erase.mp hj).1]
  · simp [Matrix.updateCol, Pi.single_apply]

theorem derivative_charpoly_eq_trace_adjugate (A : Matrix n n R) :
  derivative A.charpoly = trace (charmatrix A).adjugate := by
  rw [Matrix.charpoly, Matrix.det_apply']
  simp only [map_sum, derivative_mul, derivative_intCast, zero_mul, zero_add,
    derivative_prod_finset, derivative_charmatrix_entry, mul_sum]
  unfold Matrix.trace
  simp only [Matrix.diag, adj_diagonal_col, Matrix.det_apply', prod_updated]
  rw [sum_comm]

#print axioms derivative_charpoly_eq_trace_adjugate
end AdS5CFT4.SUSY.ExteriorNewton

import AdS5CFT4.SUSY.SU2HolomorphicGramHighest
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Exact only-needed relation for the upper Hilbert
bound: the square of the actual Pauli-coordinate
orientation equals the determinant of its Gram matrix.
No independence or absence of other relations is assumed. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open Matrix MvPolynomial Finset
open scoped BigOperators Matrix

def coordinateMatrix:Matrix (Fin 3) (Fin 3) Three:=fun i r=>X (i,r)
def gramMatrix:Matrix (Fin 3) (Fin 3) Three:=fun i j=>gramEntry i j

lemma coordinate_det:coordinateMatrix.det=determinantState:=by
  rw [Matrix.det_fin_three]
  unfold coordinateMatrix determinantState
  ring

lemma actual_gram_matrix:gramMatrix=coordinateMatrix*coordinateMatrix.transpose:=by
  ext i j
  rfl

theorem gram_det_relation:
    determinantState^2=gramMatrix.det:=by
  rw [actual_gram_matrix,Matrix.det_mul,Matrix.det_transpose,coordinate_det,pow_two]

theorem gram_det_explicit:
    determinantState^2=gramEntry 0 0*gramEntry 1 1*gramEntry 2 2+
      2*gramEntry 0 1*gramEntry 0 2*gramEntry 1 2-
      gramEntry 0 0*gramEntry 1 2^2-gramEntry 1 1*gramEntry 0 2^2-
      gramEntry 2 2*gramEntry 0 1^2:=by
  rw [gram_det_relation,Matrix.det_fin_three]
  unfold gramMatrix
  rw [gram_symm 1 0,gram_symm 2 0,gram_symm 2 1]
  ring

#print axioms gram_det_relation
#print axioms gram_det_explicit
end AdS5CFT4.SUSY.SU2Holomorphic

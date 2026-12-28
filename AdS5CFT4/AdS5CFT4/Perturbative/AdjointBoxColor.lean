import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Basis

/-! # Exact adjoint box color tensor

The cubic Yang–Mills coupling acts by the matrix commutator. In product
indices on an N×N color matrix, the adjoint insertion is
A ⊗ 1 − 1 ⊗ Aᵀ. Contract the actual four internal color indices of a
one-loop box with this insertion, not a postulated ribbon multiplicity.
Both orientations and all six two-boundary terms follow from the trace.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointBox
open Matrix
open scoped Kronecker BigOperators
set_option linter.unusedSimpArgs false
variable {N : ℕ}
abbrev M (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev K (N : ℕ) := Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ

def lr (A B : M N) : K N := A ⊗ₖ Bᵀ
theorem lr_mul (A B C D : M N) : lr A B * lr C D = lr (A*C) (D*B) := by
  unfold lr
  rw [←Matrix.mul_kronecker_mul,Matrix.transpose_mul]
theorem lr_trace (A B : M N) : (lr A B).trace=A.trace*B.trace := by
  simp [lr,Matrix.trace_kronecker]
def insertion (A : M N) : K N := lr A 1 - lr 1 A

theorem actual_insertion (A X : M N) (i j : Fin N) :
    (insertion A).mulVec (fun ij => X ij.1 ij.2) (i,j) = (A*X-X*A) i j := by
  simp only [Matrix.mulVec, dotProduct, insertion, lr, Matrix.transpose_one, Matrix.sub_apply, Matrix.kronecker_apply,
    Matrix.transpose_apply, sub_mul, Finset.sum_sub_distrib, Fintype.sum_prod_type, Matrix.mul_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    simp [Matrix.one_apply]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp [Matrix.one_apply,mul_comm]

def loop (A B C D : M N) : ℂ :=
  (insertion A * insertion B * insertion C * insertion D).trace

def single (A B C D : M N) : ℂ :=
  (A*B*C*D).trace + (D*C*B*A).trace

def double (A B C D : M N) : ℂ :=
  (A*B).trace*(C*D).trace+(A*C).trace*(B*D).trace+(A*D).trace*(B*C).trace

#print axioms actual_insertion
end AdS5CFT4.Perturbative.AdjointBox

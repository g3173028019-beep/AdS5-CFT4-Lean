import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
/-! # Actual maximal-giant one-slot determinant and endpoint removal

The normalized epsilon insertion is a cofactor contraction, not
Tr(W) times an assumed independent giant. With either endpoint equal
to the brane matrix Z it becomes exactly det(Z) Tr(W_rest), even at
singular Z. This is the algebraic origin of the projected-out open
word at leading planar order. The relative free-field large-N norm and
the one-loop heavy-giant projection are external physical inputs.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantOpen
open Matrix Finset
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def marked (Z W : Matrix ι ι R) : R := (Z.adjugate*W).trace

theorem actual_cofactor (Z W : Matrix ι ι R) :
    marked Z W=∑ i,∑ j,(Z.updateRow j (Pi.single i 1)).det*W j i := by
  simp only [marked,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.adjugate_apply]

theorem factor_left (Z W : Matrix ι ι R) :
    marked Z (Z*W)=Z.det*W.trace := by
  rw [marked,←Matrix.mul_assoc,Matrix.adjugate_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.trace_smul,smul_eq_mul]

theorem factor_right (Z W : Matrix ι ι R) :
    marked Z (W*Z)=Z.det*W.trace := by
  rw [marked,←Matrix.mul_assoc,Matrix.trace_mul_comm,←Matrix.mul_assoc,
    Matrix.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul]

theorem diagonal_mark (z : ι → R) (W : Matrix ι ι R) :
    marked (Matrix.diagonal z) W=∑ i,(∏ j ∈ Finset.univ.erase i,z j)*W i i := by
  simp [marked,Matrix.adjugate_diagonal,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul]

theorem singular_probe (z : ι → R) (o : ι) (h : z o=0) (W : Matrix ι ι R) :
    marked (Matrix.diagonal z) W=(∏ j ∈ Finset.univ.erase o,z j)*W o o := by
  rw [diagonal_mark,Finset.sum_eq_single o]
  · intro i _ hi
    have H : (∏ j ∈ Finset.univ.erase i,z j)=0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi,Finset.mem_univ _⟩) h
    simp [H]
  · simp

#print axioms actual_cofactor
#print axioms factor_left
#print axioms factor_right
#print axioms singular_probe
end AdS5CFT4.Perturbative.GiantOpen

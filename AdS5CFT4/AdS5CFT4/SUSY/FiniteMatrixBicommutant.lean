import AdS5CFT4.SUSY.FiniteMatrixBlocks
/-! Finite-dimensional double commutant theorem for a unital
adjoint-stable multiplicative subspace of complex matrices.
The proof projects the whole Hilbert-Schmidt matrix space
(grade amplification by all input columns) onto the subspace.
The actual projection's column blocks commute with its left
actions. A bicommutant element therefore commutes with the
projection, and evaluating on the identity puts it in the
original subspace. No closure/topological representation axiom. -/
noncomputable section
namespace AdS5CFT4.SUSY.FiniteMatrixProjection
open Matrix Finset Submodule
open scoped Classical BigOperators Matrix

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def projectionMatrix (P:Submodule ℂ (Mat ι)) : Mat ι→ₗ[ℂ]Mat ι :=
  pack.symm.toLinearMap.comp ((projector P).comp pack.toLinearMap)

lemma matrix_projector_left (P:Submodule ℂ (Mat ι))
    (mulP:∀A∈P,∀B∈P,A*B∈P) (starP:∀A∈P,Aᴴ∈P) (A:Mat ι) (hA:A∈P) (M:Mat ι) :
    projectionMatrix P (A*M)=A*projectionMatrix P M := by
  have H:=projection_commutes_left P mulP starP A hA (pack M)
  rw [left_pack] at H
  change pack.symm ((projector P) (pack (A*M)))=A*pack.symm ((projector P) (pack M))
  rw [H]
  simp [leftOp]

lemma projection_mem (P:Submodule ℂ (Mat ι)) (A:Mat ι) : projectionMatrix P A∈P := by
  rw [←pack_mem P]
  change pack (pack.symm ((space P).starProjection (pack A)))∈space P
  rw [LinearEquiv.apply_symm_apply]
  exact (space P).starProjection_apply_mem _

lemma projection_fixed (P:Submodule ℂ (Mat ι)) (A:Mat ι) (hA:A∈P) : projectionMatrix P A=A := by
  change pack.symm ((space P).starProjection (pack A))=A
  rw [Submodule.starProjection_eq_self_iff.mpr ((pack_mem P A).mpr hA),LinearEquiv.symm_apply_apply]

theorem finite_bicommutant (P:Submodule ℂ (Mat ι))
    (oneP:(1:Mat ι)∈P) (mulP:∀A∈P,∀B∈P,A*B∈P) (starP:∀A∈P,Aᴴ∈P)
    (T:Mat ι) (HT:∀B:Mat ι,(∀A∈P,Commute A B)→Commute T B) :
    T∈P := by
  have H (i j:ι):Commute T (block (projectionMatrix P) i j) := by
    apply HT
    intro A hA
    exact commuting_blocks _ _ (matrix_projector_left P mulP starP A hA) i j
  have J:=commuting_from_blocks (projectionMatrix P) T H 1
  rw [mul_one,projection_fixed _ _ oneP,mul_one] at J
  exact J ▸ projection_mem P T

#print axioms finite_bicommutant
end AdS5CFT4.SUSY.FiniteMatrixProjection

import AdS5CFT4.SUSY.ColorPermutationAlgebra
import AdS5CFT4.SUSY.FiniteMatrixBicommutant
import AdS5CFT4.SUSY.StableColorLinear
/-! Actual Schur-Weyl centralizer at every finite rank,
including rank smaller than the word length. This uses the
independently checked power-span theorem and finite matrix
bicommutant, without assuming stable permutation independence. -/
noncomputable section
namespace AdS5CFT4.SUSY.StableColor
open Matrix Finset
open scoped Classical BigOperators Matrix

theorem centralizesAll_permSpan {N m:ℕ} (T:ColorTensor N m) (H:centralizesAll T) :
    T∈permSpan N m := by
  apply FiniteMatrixProjection.finite_bicommutant (permSpan N m) (permSpan_one N m)
    permSpan_mul permSpan_adjoint T
  intro B C
  have P:permCommutant B:=fun π=>(C _ (permutation_mem π)).symm
  have E:=permutation_commutant_powerSpan B P
  clear C P
  induction E using Submodule.span_induction with
  | mem x hx=>obtain ⟨A,rfl⟩:=hx;exact H A
  | zero=>exact Commute.zero_right _
  | add x y _ _ hx hy=>exact hx.add_right hy
  | smul z x _ hx=>
    change T*(z • x)=(z • x)*T
    rw [Matrix.mul_smul,Matrix.smul_mul,hx.eq]

theorem all_rank_GL_span {N m:ℕ} (T:ColorTensor N m) (H:centralizesGL T) :
    T∈permSpan N m := centralizesAll_permSpan T (GL_implies_all T H)

theorem all_rank_Lie_span {N m:ℕ} (T:ColorTensor N m) (H:centralizesLie T) :
    T∈permSpan N m := centralizesAll_permSpan T (Lie_implies_all T H)

#print axioms centralizesAll_permSpan
#print axioms all_rank_GL_span
#print axioms all_rank_Lie_span
end AdS5CFT4.SUSY.StableColor

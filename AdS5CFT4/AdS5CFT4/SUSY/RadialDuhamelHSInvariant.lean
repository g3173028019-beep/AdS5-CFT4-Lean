import AdS5CFT4.SUSY.RadialDuhamelPairNorm
/-! The actual matrix Hilbert--Schmidt Gram is independent of
the choice of physical orthonormal Hermitian eigenframe.
Each column applies the genuine unitary vector Parseval
identity; right action follows by the literal adjoint.
This is not an invariance claim for arbitrary trace bases. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open BigOperators Matrix FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

lemma measuredMatrixSq_left_unitary(U Q:HMat I)(hU:star U*U=1):
    measuredMatrixSq (U*Q)=measuredMatrixSq Q:=by
  unfold measuredMatrixSq
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  change normVecSq (U *ᵥ (fun i=>Q i j))=normVecSq (fun i=>Q i j)
  exact unitary_normVecSq U hU _

lemma measuredMatrixSq_star(Q:HMat I):measuredMatrixSq (star Q)=measuredMatrixSq Q:=by
  unfold measuredMatrixSq
  simp only [Matrix.star_apply,Complex.star_def,Complex.normSq_conj]
  rw [Finset.sum_comm]

lemma measuredMatrixSq_right_unitary(U Q:HMat I)(hU:U*star U=1):
    measuredMatrixSq (Q*U)=measuredMatrixSq Q:=by
  rw [←measuredMatrixSq_star (Q*U),star_mul,measuredMatrixSq_left_unitary,measuredMatrixSq_star]
  rw [star_star,hU]

theorem actual_spectral_HS_invariant(H:HMat I)(h:H.IsHermitian)(Q:HMat I):
    measuredMatrixSize (spectralRotate H h Q)=measuredMatrixSize Q:=by
  let U:HMat I:=h.eigenvectorUnitary
  have R:U*star U=1:=by dsimp [U];rw [←Unitary.coe_star,Unitary.coe_mul_star_self]
  unfold measuredMatrixSize spectralRotate
  change Real.sqrt (measuredMatrixSq (star U*Q*U))=Real.sqrt (measuredMatrixSq Q)
  rw [measuredMatrixSq_right_unitary U _ R,measuredMatrixSq_left_unitary (star U)]
  rw [star_star,R]

#print axioms actual_spectral_HS_invariant
end AdS5CFT4.SUSY.RadialDuhamel

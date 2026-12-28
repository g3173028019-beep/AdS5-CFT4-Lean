import AdS5CFT4.SUSY.RadialDuhamelSpectralRead
import AdS5CFT4.SUSY.FiniteSchurOPETensorNorm
/-! Actual Hilbert--Schmidt bound on the finite measured
absolute pair-contraction in the chosen orthonormal frame.
The matrix norm is the actual finite entry Gram, not an
unweighted trace-word tensor-coordinate estimate. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open BigOperators Matrix Real Finset FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

def measuredMatrixSq(Q:HMat I):ℝ:=∑i,∑j,Complex.normSq (Q i j)
def measuredMatrixSize(Q:HMat I):ℝ:=sqrt (measuredMatrixSq Q)

def pairAbsRead(Q:HMat I)(u v:Option I→ℂ):ℝ:=∑i,∑j,‖u i‖*‖Q i j‖*‖v j‖
lemma measuredMatrixSize_nonneg(Q:HMat I):0≤measuredMatrixSize Q:=Real.sqrt_nonneg _

theorem actual_pair_abs_bound(Q:HMat I)(u v:Option I→ℂ):
    pairAbsRead Q u v≤measuredMatrixSize Q*stateSize u*stateSize v:=by
  let f:Option I×Option I→ℝ:=fun p=>‖Q p.1 p.2‖
  let g:Option I×Option I→ℝ:=fun p=>‖u p.1‖*‖v p.2‖
  have F:(∑p,f p^2)=measuredMatrixSq Q:=by
    simp [f,measuredMatrixSq,Fintype.sum_prod_type,Complex.normSq_eq_norm_sq]
  have G:(∑p,g p^2)=normVecSq u*normVecSq v:=by
    simp [g,Fintype.sum_prod_type,mul_pow,normVecSq,Complex.normSq_eq_norm_sq,←Finset.mul_sum,←Finset.sum_mul]
  have P:pairAbsRead Q u v=∑p,f p*g p:=by
    simp [pairAbsRead,f,g,Fintype.sum_prod_type,mul_assoc,mul_left_comm,mul_comm]
  have C:=Real.sum_mul_le_sqrt_mul_sqrt univ f g
  rw [F,G,Real.sqrt_mul (normVecSq_nonneg u)] at C
  unfold measuredMatrixSize stateSize
  rw [P,mul_assoc]
  exact C

#print axioms actual_pair_abs_bound
end AdS5CFT4.SUSY.RadialDuhamel

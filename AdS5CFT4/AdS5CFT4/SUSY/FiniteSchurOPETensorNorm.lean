import AdS5CFT4.SUSY.FiniteSchurOPEFlow
/-! Actual Hilbert--Schmidt bound for the measured normalized
OPE tensor contraction, including all three external states.
The norms are the physical finite-packet Gram in its
orthonormal frame, not unweighted trace-word coordinates. -/
noncomputable section
open BigOperators Matrix Real Finset
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]
  [DecidableEq I][DecidableEq J][DecidableEq K]

def tensorSq(T:OPETensor I J K):ℝ:=∑i,∑j,∑k,Complex.normSq (T i j k)
def tensorSize(T:OPETensor I J K):ℝ:=sqrt (tensorSq T)
def stateSize(v:Option I→ℂ):ℝ:=sqrt (normVecSq v)

lemma normVecSq_nonneg(v:Option I→ℂ):0≤normVecSq v:=
  Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _
lemma tensorSq_nonneg(T:OPETensor I J K):0≤tensorSq T:=
  Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>Complex.normSq_nonneg _

theorem actual_triRead_bound(T:OPETensor I J K)(u:Option I→ℂ)(v:Option J→ℂ)(w:Option K→ℂ):
    ‖triRead T u v w‖≤tensorSize T*stateSize u*stateSize v*stateSize w:=by
  let f:Option I × Option J × Option K→ℝ:=fun p=>‖T p.1 p.2.1 p.2.2‖
  let g:Option I × Option J × Option K→ℝ:=fun p=>‖u p.1‖*‖v p.2.1‖*‖w p.2.2‖
  have H:‖triRead T u v w‖≤∑p,f p*g p:=by
    have Q:=norm_sum_le (univ:Finset (Option I × Option J × Option K))
      (fun p=>star (u p.1)*T p.1 p.2.1 p.2.2*v p.2.1*w p.2.2)
    unfold triRead
    simp only [Fintype.sum_prod_type] at Q ⊢
    refine Q.trans_eq ?_
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    apply sum_congr rfl;intro k _
    simp [f,g,norm_mul,mul_assoc,mul_left_comm,mul_comm]
  have F:(∑p,f p^2)=tensorSq T:=by
    simp [f,tensorSq,Fintype.sum_prod_type,Complex.normSq_eq_norm_sq]
  have G:(∑p,g p^2)=normVecSq u*normVecSq v*normVecSq w:=by
    simp only [g,Fintype.sum_prod_type,mul_pow,normVecSq,Complex.normSq_eq_norm_sq,
      ←Finset.mul_sum,←Finset.sum_mul]
  have C:=Real.sum_mul_le_sqrt_mul_sqrt univ f g
  rw [F,G,Real.sqrt_mul (mul_nonneg (normVecSq_nonneg u) (normVecSq_nonneg v)),
    Real.sqrt_mul (normVecSq_nonneg u)] at C
  unfold tensorSize stateSize
  have Q:=H.trans C
  convert Q using 1
  ring

#print axioms actual_triRead_bound
end AdS5CFT4.SUSY.FiniteSchur

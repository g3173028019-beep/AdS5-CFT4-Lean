import AdS5CFT4.Gauge.KKNonlinearTData
import AdS5CFT4.Gauge.SO6CriticalOrbit
/-! Obtain a real nonsingular Gram factor A of any original
positive symmetric scalar T, from the already checked arbitrary
real orthogonal spectral conjugation, not a diagonal ansatz. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
set_option maxRecDepth 1800
set_option linter.constructorNameAsVariable false
theorem real_positive_Gram(Ts:Mat)(hs:Tsᵀ=Ts)(hp:positiveScalar Ts):
    ∃A:Mat,A.det≠0∧Ts=Aᵀ*A:=by
  have hH:Ts.IsHermitian:=by simpa [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hP:Ts.PosDef:=Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hH,fun x hx=>by
    simpa [dot,action,dotProduct] using hp x hx⟩
  obtain ⟨O,_,hO⟩:=AdS5CFT4.Gauge.SO6.real_spectral_conjugation hH
  let D:Mat:=diagonal (fun i:I=>sqrt (hH.eigenvalues i))
  let A:=D*Oᵀ
  have dd:Dᵀ*D=diagonal hH.eigenvalues:=by
    unfold D
    rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [←pow_two,sq_sqrt (hP.eigenvalues_pos i).le]
  have E:Ts=Aᵀ*A:=by
    unfold A
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,
      show O*Dᵀ*(D*Oᵀ)=O*(Dᵀ*D)*Oᵀ by noncomm_ring,dd]
    exact hO
  refine ⟨A,?_,E⟩
  have P:=hP.det_pos
  intro Z
  rw [E,Matrix.det_mul,Matrix.det_transpose,Z,mul_zero] at P
  exact (lt_irrefl 0) P
#print axioms real_positive_Gram
end AdS5CFT4.Gauge.KKNonAbelian

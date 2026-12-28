import AdS5CFT4.Moduli.LLMTraceStates
import AdS5CFT4.Protected.QuadraticTraceSplit
/-! The single-trace action holds as a literal polynomial on *all*
complex matrices, not just normal matrices or eigenvalues. The analytic
extension uses the separation of holomorphic functions by Hermitian
matrices and a genuine unitary diagonalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Edge
open Matrix MvPolynomial Finset
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSchurQuotient
open AdS4CFT3.D4FluxActualSchurSignedPowerTransition
open AdS4CFT3.D4FluxActualSchurCrossingParity (landing)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (MatrixPoly)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (Mat readMatrix actual_operator_similarity)
open AdS4CFT3.M2ActualProtectedTraceHermitianRestriction (hermitian_polynomial_separates)
open AdS5CFT4.Protected.TraceSplit (tr mat)
def coefficient {N:ℕ}(m:GNO N)(d:ℕ)(i:Fin N):ℂ:=(-1)^((landing (fill m) i d).val-i.val)
theorem eval_trace {N:ℕ}(A:Mat N)(d:ℕ):eval (readMatrix A) (tr N d)=(A^d).trace:=by
  let f:=MvPolynomial.eval (readMatrix A)
  have v:f.mapMatrix (mat N)=A:=by ext i j;simp [f,mat,RingHom.mapMatrix_apply,readMatrix]
  change f ((mat N^d).trace)=_
  rw [AddMonoidHom.map_trace]
  change (f.mapMatrix (mat N^d)).trace=_
  rw [map_pow,v]

theorem field_transition {N:ℕ}(m:GNO N)(d:ℕ):
    tr N d*field m=∑i:Fin N,if h:Valid m d i then
      C (coefficient m d i)*field (shiftedMagnetic m d i h) else 0:=by
  classical
  apply sub_eq_zero.mp;apply hermitian_polynomial_separates;intro A herm
  let U:=herm.eigenvectorUnitary
  let v:Fin N→ℂ:=Complex.ofReal ∘ herm.eigenvalues
  have spec:A=(U:Mat N)*Matrix.diagonal v*star (U:Mat N):=by
    rw [herm.spectral_theorem,Unitary.conjStarAlgAut_apply];rfl
  have f(q:GNO N):eval (readMatrix A) (field q)=eval v (schur (fill q).val):=by
    rw [spec,show eval (readMatrix ((U:Mat N)*Matrix.diagonal v*star (U:Mat N))) (field q)=_ from
      actual_operator_similarity (reprezent q) _ _ _ (Unitary.coe_star_mul_self U)]
    exact actual_state q v
  have a:A=Unitary.conjStarAlgAut ℂ (Mat N) U (Matrix.diagonal v):=by rw [spec,Unitary.conjStarAlgAut_apply]
  have pow:A^d=(U:Mat N)*(Matrix.diagonal v)^d*star (U:Mat N):=by rw [a,←map_pow,Unitary.conjStarAlgAut_apply]
  have t:(A^d).trace=eval v (monomialTrace N d):=by
    rw [pow,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self U,Matrix.one_mul]
    simp [monomialTrace,Matrix.diagonal_pow,Matrix.trace,Matrix.diag]
  rw [map_sub,sub_eq_zero,map_mul,eval_trace,t,f,←map_mul,sign_action,map_sum,map_sum]
  apply sum_congr rfl;intro i _
  by_cases h:Valid m d i <;> simp [h,f,coefficient]
#print axioms field_transition
end AdS5CFT4.Moduli.LLM.Edge

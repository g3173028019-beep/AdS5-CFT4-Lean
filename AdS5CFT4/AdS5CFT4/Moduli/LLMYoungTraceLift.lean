import AdS5CFT4.Moduli.LLMSymmetricTraceLift
/-! Every half-BPS Young label is represented on the two polynomial
domains by a *single* trace word polynomial. Equality in the matrix
sector is equality on all complex matrices: diagonals alone do not
separate arbitrary non-invariant holomorphic polynomials. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Radial
open Matrix MvPolynomial Finset Edge
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS4CFT3.D4FluxActualSchurQuotient (sea schur numerator bialternant)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (Mat readMatrix actual_operator_similarity)
open AdS4CFT3.M2ActualProtectedTraceHermitianRestriction (hermitian_polynomial_separates)
open AdS4CFT3.M2ActualProtectedDiagonalTraceSpace (diagonalRestrict eval_diagonalRestrict original_diag_symmetric)
open AdS5CFT4.Protected.TraceSplit (tr)
theorem unitary_trace_eval {N:ℕ}(A:Mat N)(U:unitary (Mat N))(k:ℕ):
    eval (readMatrix ((U:Mat N)*A*star (U:Mat N))) (tr N k)=eval (readMatrix A) (tr N k):=by
  have e:(U:Mat N)*A*star (U:Mat N)=Unitary.conjStarAlgAut ℂ (Mat N) U A:=by rw [Unitary.conjStarAlgAut_apply]
  rw [eval_trace,eval_trace,e,←map_pow,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self U,Matrix.one_mul]
theorem unitary_realization {N:ℕ}(A:Mat N)(U:unitary (Mat N))(p:Letters):
    eval (readMatrix ((U:Mat N)*A*star (U:Mat N))) (M N p)=eval (readMatrix A) (M N p):=by
  induction p using MvPolynomial.induction_on with
  | C c=>simp [mc]
  | add p q a b=>simp [a,b]
  | mul_X p n h=>simp only [map_mul,matrix_letter,h,unitary_trace_eval]

theorem young_lift {N:ℕ}(m:GNO N):∃p:Letters,M N p=field m ∧ sea N*E N p=numerator (fill m).val:=by
  obtain ⟨p,hp⟩:=symmetric_mem N (diagonalRestrict (field m)) (original_diag_symmetric (reprezent m))
  change E N p=diagonalRestrict (field m) at hp
  refine ⟨p,?_,?_⟩
  · apply sub_eq_zero.mp;apply hermitian_polynomial_separates;intro A herm
    let U:=herm.eigenvectorUnitary
    let v:Fin N→ℂ:=Complex.ofReal ∘ herm.eigenvalues
    have spec:A=(U:Mat N)*Matrix.diagonal v*star (U:Mat N):=by
      rw [herm.spectral_theorem,Unitary.conjStarAlgAut_apply];rfl
    rw [map_sub,sub_eq_zero,spec,unitary_realization,
      show eval (readMatrix ((U:Mat N)*Matrix.diagonal v*star (U:Mat N))) (field m)=_ from
        actual_operator_similarity (reprezent m) _ _ _ (Unitary.coe_star_mul_self U),
      ←eval_diagonalRestrict,restrict_realization,hp,eval_diagonalRestrict]
    rfl
  · rw [hp,restriction,bialternant]
#print axioms young_lift
end AdS5CFT4.Moduli.LLM.Radial

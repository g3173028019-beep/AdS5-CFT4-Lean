import AdS5CFT4.Moduli.LLMRectangularPeriods
import AdS5CFT4.Protected.ExteriorSchur

/-! Actual full complex-adjoint matrix representative of the black
annulus with K holes: (det Z)^K in all N² entries. The Hermitian
restriction identity extends it to nonnormal and Jordan matrices, so
it is stronger than an identity only on distinct diagonal eigenvalues. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (MatrixPoly literalOperator)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (Mat readMatrix actual_operator_similarity)
open AdS4CFT3.M2ActualProtectedTraceHermitianRestriction (hermitian_polynomial_separates)
open AdS4CFT3.M2ActualProtectedDiagonalTraceSpace (diagonalRestrict eval_diagonalRestrict diagMap)
open AdS5CFT4.Protected.TraceSector
open AdS5CFT4.Protected.Exterior (entries)
open Matrix MvPolynomial Real Set MeasureTheory
open scoped BigOperators
def detPower(N K:ℕ):MatrixPoly N:=(entries N).det^K
theorem detPower_eval {N K:ℕ}(M:Mat N):MvPolynomial.eval (readMatrix M) (detPower N K)=M.det^K:=by
  rw [detPower,map_pow,RingHom.map_det]
  congr 2;apply Matrix.ext;intro i j;simpa [entries,Matrix.map_apply,readMatrix]

theorem full_rect_operator {N K:ℕ}(u:Coefficients (N*K))
    (hu:(Submodule.Quotient.mk u : Sector N (N*K))=schurBasis N (N*K) (rectLabel N K)):
    literalOperator (N:=N) u=detPower N K:=by
  have d:=literal_cartan_det N K
  rw [←hu,restrict_mk] at d
  have diag(v:Fin N→ℂ):
      MvPolynomial.eval (readMatrix (Matrix.diagonal v)) (literalOperator (N:=N) u)=
      (Matrix.diagonal v).det^K:=by
    change diagonalRestrict (literalOperator (N:=N) u)=_ at d
    rw [←eval_diagonalRestrict,d,Matrix.det_diagonal];simp
  apply sub_eq_zero.mp
  apply hermitian_polynomial_separates
  intro A herm
  let U:=herm.eigenvectorUnitary
  let v:Fin N→ℂ:=Complex.ofReal ∘ herm.eigenvalues
  have spec:A=(U:Mat N)*Matrix.diagonal v*star (U:Mat N):=by
    rw [herm.spectral_theorem,Unitary.conjStarAlgAut_apply];rfl
  have left: MvPolynomial.eval (readMatrix A) (literalOperator (N:=N) u)=(Matrix.diagonal v).det^K:=by
    rw [spec,actual_operator_similarity u _ _ _ (Unitary.coe_star_mul_self U),diag]
  have m: (U:Mat N).det*(star (U:Mat N)).det=1:=by rw [←Matrix.det_mul,show (U:Mat N)*star (U:Mat N)=1 from Unitary.coe_mul_star_self U,Matrix.det_one]
  have dd:A.det=(Matrix.diagonal v).det:=by
    rw [spec,Matrix.det_mul,Matrix.det_mul,mul_right_comm,m,one_mul]
  rw [map_sub,detPower_eval,left,dd,sub_self]

theorem rectangle_has_representative(N K:ℕ):
    ∃u:Coefficients (N*K),(Submodule.Quotient.mk u:Sector N (N*K))=schurBasis N (N*K) (rectLabel N K) ∧
      literalOperator (N:=N) u=detPower N K:=by
  obtain ⟨u,e⟩:=(LinearMap.ker (literalMap N (N*K))).mkQ_surjective (schurBasis N (N*K) (rectLabel N K))
  exact ⟨u,e,full_rect_operator u e⟩
#print axioms full_rect_operator
#print axioms rectangle_has_representative
end AdS5CFT4.Moduli.LLM.Flux

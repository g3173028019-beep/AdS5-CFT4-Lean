import AdS5CFT4.Protected.UnitaryTraceSector
import AdS5CFT4.Protected.TraceWickTwo
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! # SU(N) is the centered matrix integral, not the U(N) integral
After linear projection from the full complex matrix oscillator to its traceless
hyperplane, the exact finite-rank Gram radical is determined by diagonal matrices
with zero trace. Arbitrary nonnormal and nondiagonalizable traceless matrices are
included using the earlier Hermitian polynomial separation lemma. -/
noncomputable section
namespace AdS5CFT4.Protected.Traceless
open Finset MvPolynomial Matrix
open scoped Classical ComplexConjugate
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalOperator MatrixPoly EdgeColor)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (Mat readMatrix actual_operator_similarity)
open AdS4CFT3.M2ActualProtectedTraceHermitianRestriction (hermitian_polynomial_separates)
open AdS4CFT3.M2ActualProtectedDiagonalTraceSpace (DiagPoly diagMap diagonalRestrict eval_diagonalRestrict)
variable {N n : ℕ}

def traceCoord (N : ℕ) : MatrixPoly N := ∑ i, X (i,i)
def project (N : ℕ) : MatrixPoly N →ₐ[ℂ] MatrixPoly N :=
  aeval (fun e => X e - (if e.1 = e.2 then C ((N:ℂ)⁻¹) * traceCoord N else 0))

theorem eval_project (p : MatrixPoly N) (Z : Mat N) :
    eval (readMatrix Z) (project N p) = eval (readMatrix (tracelessPart Z)) p := by
  rw [project, aeval_def, eval_eval₂]
  have h : (eval (readMatrix Z)).comp (algebraMap ℂ (MatrixPoly N)) = RingHom.id ℂ := by ext z; simp
  rw [h, eval₂_id]
  apply congrArg (fun x => eval x p)
  funext e
  rcases e with ⟨i,j⟩
  by_cases hij : i=j
  · subst j
    simp [traceCoord, readMatrix, tracelessPart, Matrix.trace, Matrix.sub_apply, div_eq_inv_mul]
  · simp [traceCoord, readMatrix, tracelessPart, Matrix.sub_apply, Matrix.one_apply_ne hij, hij]

/-- Integral under the *pushforward* of the full Gaussian by orthogonal trace subtraction,
written as its pullback integral. Every trace polynomial on sl_N is covered. -/
def centeredGram (N : ℕ) (a b : TraceType n → ℂ) : ℂ :=
  Gaussian.inner (project N (literalOperator a)) (project N (literalOperator b))

theorem centered_zero_iff (N : ℕ) (hN : N ≠ 0) (a : TraceType n → ℂ) :
    centeredGram N a a = 0 ↔ ∀ Z : Mat N, Z.trace = 0 →
      eval (readMatrix Z) (literalOperator a) = 0 := by
  rw [centeredGram, Gaussian.inner_self_zero_iff]
  constructor
  · intro H Z hz
    have tmp := congrArg (eval (readMatrix Z)) H
    simpa [eval_project, tracelessPart, hz] using tmp
  · intro H
    apply MvPolynomial.funext
    intro X
    let Z : Mat N := Matrix.of (fun i j => X (i,j))
    change eval (readMatrix Z) (project N (literalOperator a)) = 0
    rw [eval_project]
    exact H _ (tracelessPart_trace hN Z)

private theorem center_similarity (Z U V : Mat N) (h : U*V=1) (h' : V*U=1) :
    tracelessPart (U*Z*V) = U*(tracelessPart Z)*V := by
  have tr : (U*Z*V).trace = Z.trace := by rw [Matrix.trace_mul_cycle, h', one_mul]
  simp [tracelessPart, tr, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h]

private def shift (v : Fin N→ℂ) (i : Fin N) : ℂ := v i - (∑ j,v j)/N

private theorem center_diag (v : Fin N→ℂ) : tracelessPart (diagonal v) = diagonal (shift v) := by
  ext i j
  by_cases hij : i=j
  · subst j
    simp [tracelessPart, Matrix.sub_apply, shift]
  · simp [tracelessPart, Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]

theorem centered_zero_iff_diagonal (N : ℕ) (hN : N ≠ 0) (a : TraceType n → ℂ) :
    centeredGram N a a = 0 ↔ ∀ v : Fin N→ℂ, (∑ i,v i)=0 →
      eval v (diagMap N n a)=0 := by
  constructor
  · intro h v hv
    rw [show diagMap N n a = diagonalRestrict (literalOperator a) by rfl, eval_diagonalRestrict]
    exact (centered_zero_iff N hN a).mp h (diagonal v) (by simpa using hv)
  · intro H
    rw [centeredGram, Gaussian.inner_self_zero_iff]
    apply hermitian_polynomial_separates
    intro A ha
    let U := ha.eigenvectorUnitary
    let v : Fin N → ℂ := Complex.ofReal ∘ ha.eigenvalues
    have hs : A = (U:Mat N) * diagonal v * star (U:Mat N) := by
      rw [ha.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rfl
    have hu : (U:Mat N)*star (U:Mat N)=1 := Unitary.coe_mul_star_self U
    have hv : star (U:Mat N)*(U:Mat N)=1 := Unitary.coe_star_mul_self U
    rw [eval_project, hs, center_similarity (diagonal v) (U:Mat N) (star (U:Mat N)) hu hv,
      actual_operator_similarity _ _ _ _ hv, center_diag, ← eval_diagonalRestrict]
    apply H
    have hz := tracelessPart_trace hN (diagonal v)
    simpa [center_diag] using hz

/-- e₁ is the sum of eigenvalues; this polynomial is the only additional diagonal
relation imposed on the trace ring by removing the abelian center. -/
def total (N : ℕ) : DiagPoly N := ∑ i, X i

def projectDiag (N : ℕ) : DiagPoly N →ₐ[ℂ] DiagPoly N :=
  aeval (fun i => X i - C ((N:ℂ)⁻¹)*total N)

theorem eval_projectDiag (F : DiagPoly N) (v : Fin N→ℂ) :
    eval v (projectDiag N F) = eval (shift v) F := by
  rw [projectDiag, aeval_def, eval_eval₂]
  have h : (eval v).comp (algebraMap ℂ (DiagPoly N)) = RingHom.id ℂ := by ext z; simp
  rw [h, eval₂_id]
  apply congrArg (fun x => eval x F)
  funext i
  simp [total, shift, div_eq_inv_mul]

private theorem project_mod (F : DiagPoly N) :
    Ideal.Quotient.mk (Ideal.span {total N}) (projectDiag N F) =
    Ideal.Quotient.mk (Ideal.span {total N}) F := by
  let I : Ideal (DiagPoly N) := Ideal.span {total N}
  have kill : Ideal.Quotient.mk I (total N) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have h : (Ideal.Quotient.mk I).comp (projectDiag N).toRingHom = Ideal.Quotient.mk I := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [projectDiag]
    · intro i; simp [projectDiag, kill]
  exact DFunLike.congr_fun h F

theorem all_degree_trace_relation (N : ℕ) (hN : N ≠ 0) (a : TraceType n→ℂ) :
    centeredGram N a a = 0 ↔ total N ∣ diagMap N n a := by
  rw [centered_zero_iff_diagonal N hN]
  constructor
  · intro h
    have hp : projectDiag N (diagMap N n a)=0 := by
      apply MvPolynomial.funext
      intro v
      rw [map_zero, eval_projectDiag]
      apply h
      simpa [center_diag] using tracelessPart_trace hN (diagonal v)
    have hm := project_mod (diagMap N n a)
    rw [hp,map_zero] at hm
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm.symm)
  · rintro ⟨F,hF⟩ v h
    rw [hF, map_mul]
    simp [total, h]

end AdS5CFT4.Protected.Traceless
#print axioms AdS5CFT4.Protected.Traceless.centered_zero_iff
#print axioms AdS5CFT4.Protected.Traceless.centered_zero_iff_diagonal
#print axioms AdS5CFT4.Protected.Traceless.all_degree_trace_relation

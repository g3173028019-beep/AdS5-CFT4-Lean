import AdS5CFT4.Protected.SymmetricSchur
import AdS5CFT4.Protected.ExteriorSchur
import AdS4CFT3.M2ActualProtectedDiagonalBlockProduct

/-! # Actual protected giant-branch extremal matrix integrals
A completely symmetric outgoing charge-J state has the same finite-N coupling
to *any* incoming trace cycle pattern of total degree J. Specializing the two
incoming states to symmetric giants gives an exact extremal three-point numerator.
The quantity below is unnormalized and does not assert a supergravity calculation. -/
noncomputable section
namespace AdS5CFT4.Protected.Giant
open MeasureTheory Finset MvPolynomial
open scoped Classical ComplexConjugate
open SymmetricRow ColorLoops
open AdS4CFT3.M2AllRankTraceGram (TraceType blockTrace)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalTrace MatrixPoly)
variable {N n m : ℕ}

private theorem sum_left {α : Type*} [Fintype α] (a : ℂ) (F : α → MatrixPoly N) (G : MatrixPoly N) :
    Gaussian.inner (a • ∑ i, F i) G = conj a * ∑ i, Gaussian.inner (F i) G := by
  simp_rw [Gaussian.inner, smul_eq_C_mul, map_mul, eval_C, map_sum, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => Gaussian.integrable_pair _ _)]

private theorem sum_right {α : Type*} [Fintype α] (a : ℂ) (F : MatrixPoly N) (G : α → MatrixPoly N) :
    Gaussian.inner F (a • ∑ i, G i) = a * ∑ i, Gaussian.inner F (G i) := by
  simp_rw [Gaussian.inner, smul_eq_C_mul, map_mul, eval_C, map_sum]
  simp_rw [mul_left_comm _ a, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => (Gaussian.integrable_pair F (G i)).const_mul a)]
  simp only [integral_const_mul]

private def meshEquiv (t p : TraceType n) : TraceType n ≃ TraceType n :=
  (Equiv.inv _).trans (Equiv.mulLeft (p⁻¹*t*p))

theorem row_against_trace (N : ℕ) (t : TraceType n) :
    Gaussian.inner (row N n) (literalTrace t) = (N.ascFactorial n:ℂ) := by
  unfold row
  rw [sum_left]
  simp_rw [actual_loop_gram]
  rw [Finset.sum_comm]
  have h (p : TraceType n) :
      ∑ s : TraceType n, (N:ℂ)^cycles (loopPerm s t p) = (N.ascFactorial n:ℂ) := by
    have e := Equiv.sum_comp (meshEquiv t p) (fun s : TraceType n => (N:ℂ)^cycles s)
    change (∑ s : TraceType n,(N:ℂ)^cycles (loopPerm s t p)) = _ at e
    rw [e]
    have b := sum_mesh N n
    rw [Nat.multichoose_eq, ←Nat.ascFactorial_eq_factorial_mul_choose'] at b
    exact_mod_cast b
  simp [h,Fintype.card_perm, ←mul_assoc, Nat.factorial_ne_zero]

theorem row_product (N n m : ℕ) :
    row N n * row N m =
      (((n.factorial:ℂ)⁻¹ * (m.factorial:ℂ)⁻¹)) •
      (∑ s : TraceType n, ∑ t : TraceType m, literalTrace (blockTrace s t)) := by
  unfold row
  rw [smul_mul_smul_comm, Finset.sum_mul]
  simp_rw [Finset.mul_sum, AdS4CFT3.M2ActualProtectedDiagonalBlockProduct.literal_block_product]

/-- Exact (J,K,J+K) protected trace-Gaussian numerator in the single-row channel. -/
theorem row_extremal (N n m : ℕ) :
    Gaussian.inner (row N (n+m)) (row N n * row N m) = (N.ascFactorial (n+m):ℂ) := by
  rw [row_product, sum_right]
  have h (s : TraceType n) :
      Gaussian.inner (row N (n+m)) (∑ t : TraceType m, literalTrace (blockTrace s t)) =
        (m.factorial:ℂ)*N.ascFactorial (n+m) := by
    have e := sum_right (1:ℂ) (row N (n+m)) (fun t : TraceType m => literalTrace (N:=N) (blockTrace s t))
    simpa [row_against_trace,Fintype.card_perm] using e
  simp [h, Fintype.card_perm]
  field_simp

theorem actual_giant_norms (N J : ℕ) :
    Gaussian.inner (row N J) (row N J) = (N.ascFactorial J:ℂ) ∧
    Gaussian.inner (Exterior.column N J) (Exterior.column N J) = (N.descFactorial J:ℂ) := by
  constructor
  · rw [row_norm, Nat.multichoose_eq, Nat.ascFactorial_eq_factorial_mul_choose']
  · rw [Exterior.column_norm, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

end AdS5CFT4.Protected.Giant
#print axioms AdS5CFT4.Protected.Giant.row_against_trace
#print axioms AdS5CFT4.Protected.Giant.row_extremal
#print axioms AdS5CFT4.Protected.Giant.actual_giant_norms

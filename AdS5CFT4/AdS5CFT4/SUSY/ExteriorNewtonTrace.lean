import AdS5CFT4.SUSY.ExteriorNewtonDerivative
/-! The genuine adjugate recurrence over an arbitrary commutative
ring. Vanishing traces of all positive powers forces the polynomial
Jacobi identity X*p'=n*p, without eigenvalues. -/
noncomputable section
namespace AdS5CFT4.SUSY.ExteriorNewton
open Matrix Polynomial Finset
open scoped Classical BigOperators
variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

def f (A : Matrix n n R) (k : ℕ) : R[X] :=
 trace ((charmatrix A).adjugate * (A.map C)^k)

lemma char_smul_sub (A : Matrix n n R) :
  charmatrix A = (X : R[X]) • (1 : Matrix n n R[X]) - A.map C := by
  ext i j
  by_cases h : i=j
  · subst j; simp [Matrix.one_apply]
  · simp [charmatrix_apply_ne _ _ _ h, Matrix.one_apply, h]

lemma recurrence (A : Matrix n n R) (k : ℕ) :
  X * f A k - f A (k+1) = A.charpoly * C (trace (A^k)) := by
  let J := (charmatrix A).adjugate
  let B : Matrix n n R[X] := A.map C
  have E : J * ((X:R[X]) • (1 : Matrix n n R[X]) - B) =
      A.charpoly • (1 : Matrix n n R[X]) := by
    change (charmatrix A).adjugate * ((X:R[X]) • (1 : Matrix n n R[X]) - A.map C) = _
    rw [← char_smul_sub A]
    exact Matrix.adjugate_mul (charmatrix A)
  have H : (X:R[X]) • (J * B^k) - J * B^(k+1) = A.charpoly • B^k := by
    calc
      _ = (J * ((X:R[X]) • (1 : Matrix n n R[X]) - B)) * B^k := by
        rw [mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_mul, Matrix.smul_mul, Matrix.mul_assoc, ← pow_succ']
      _ = _ := by rw [E, Matrix.smul_mul, Matrix.one_mul]
  have F := congrArg (Matrix.trace : Matrix n n R[X] → R[X]) H
  rw [trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at F
  have G : trace (B^k) = C (trace (A^k)) := by
    change trace ((A.map C)^k) = _
    rw [← Matrix.map_pow A C k, ← AddMonoidHom.map_trace C (A^k)]
  rw [G] at F
  exact F

lemma coeff_f (A : Matrix n n R) (k d : ℕ) :
  (f A k).coeff d = ∑ i, ∑ j, ((charmatrix A).adjugate i j).coeff d * (A^k) j i := by
  unfold f
  rw [← Matrix.map_pow A C k]
  simp only [trace, Matrix.diag, Matrix.mul_apply, finsetSum_coeff, Matrix.map_apply, coeff_mul_C]

lemma positive_f (A : Matrix n n R) (h : ∀ k : ℕ, 0<k → trace (A^k)=0) (j : ℕ) :
  f A (j+1) = X^j * f A 1 := by
  induction j with
  | zero => simp
  | succ j IH =>
    have E := recurrence A (j+1)
    rw [h _ (by omega), map_zero, mul_zero, sub_eq_zero] at E
    rw [← E, IH, pow_succ', mul_assoc]

theorem positive_trace_adjugate_zero (A : Matrix n n R)
    (h : ∀ k : ℕ, 0<k → trace (A^k)=0) : f A 1 = 0 := by
  let d : ℕ := (univ : Finset (n×n)).sup
    (fun p => ((charmatrix A).adjugate p.1 p.2).natDegree) + 1
  apply Polynomial.ext
  intro m
  have H : (f A (d+1)).coeff (m+d)=0 := by
    rw [coeff_f]
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    have P : ((charmatrix A).adjugate i j).natDegree ≤ d-1 := by
      dsimp [d]
      exact le_sup (f := fun p : n×n => ((charmatrix A).adjugate p.1 p.2).natDegree) (mem_univ (i,j))
    rw [coeff_eq_zero_of_natDegree_lt (by dsimp [d] at *; omega), zero_mul]
  rw [positive_f A h, mul_comm, coeff_mul_X_pow] at H
  simpa using H

theorem differential (A : Matrix n n R) (h : ∀ k : ℕ, 0<k → trace (A^k)=0) :
  X * A.charpoly.derivative = (Fintype.card n : R[X]) * A.charpoly := by
  have H := recurrence A 0
  rw [show f A 0 = A.charpoly.derivative by simp [f,derivative_charpoly_eq_trace_adjugate],
    positive_trace_adjugate_zero A h, sub_zero] at H
  simpa [trace_one, mul_comm] using H

#print axioms differential
end AdS5CFT4.SUSY.ExteriorNewton

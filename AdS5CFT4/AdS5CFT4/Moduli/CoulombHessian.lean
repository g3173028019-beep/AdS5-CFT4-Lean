import AdS5CFT4.Moduli.JointDiagonal

/-! The quadratic term is taken on an affine real path in the *original*
Hermitian six-scalar potential. Both color indices are kept, with no regularity
assumption on their eigenvalue separation. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix Filter
open scoped BigOperators Matrix Topology

theorem diagonalScalars_hermitian {N : ℕ} (x : Positions N) :
    HermitianScalars (diagonalScalars x) :=
  fun _ ↦ Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ by simp [IsSelfAdjoint]

def shiftedScalars {N : ℕ} (x : Positions N) (Y : Scalars N) (t : ℝ) : Scalars N :=
  fun I ↦ diagonalScalars x I + (t : ℂ) • Y I

theorem shiftedScalars_hermitian {N : ℕ} (x : Positions N) {Y : Scalars N}
    (hY : HermitianScalars Y) (t : ℝ) : HermitianScalars (shiftedScalars x Y t) :=
  fun I ↦ (diagonalScalars_hermitian x I).add ((hY I).smul (by simp [IsSelfAdjoint]))

def linearBracket {N : ℕ} (x : Positions N) (Y : Scalars N) (I J : Fin 6) : Color N :=
  bracket (diagonalScalars x I) (Y J) + bracket (Y I) (diagonalScalars x J)

def displacement {N : ℕ} (x : Positions N) (a b : Fin N) (I : Fin 6) : ℝ :=
  x a I - x b I

theorem linearBracket_entry {N : ℕ} (x : Positions N) (Y : Scalars N) (I J : Fin 6)
    (a b : Fin N) : linearBracket x Y I J a b =
    (displacement x a b I : ℂ) * Y J a b - (displacement x a b J : ℂ) * Y I a b := by
  simp only [linearBracket, bracket, diagonalScalars, displacement, Matrix.add_apply,
    Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Complex.ofReal_sub]
  ring

theorem bracket_shifted {N : ℕ} (x : Positions N) (Y : Scalars N) (t : ℝ) (I J : Fin 6) :
    bracket (shiftedScalars x Y t I) (shiftedScalars x Y t J) =
      (t : ℂ) • (linearBracket x Y I J + (t : ℂ) • bracket (Y I) (Y J)) := by
  have hD := (Matrix.commute_diagonal (fun a ↦ (x a I : ℂ)) (fun a ↦ (x a J : ℂ))).eq
  change diagonalScalars x I * diagonalScalars x J = diagonalScalars x J * diagonalScalars x I at hD
  simp only [shiftedScalars, linearBracket, bracket, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, hD, smul_smul, smul_add, smul_sub]
  module

theorem frobeniusSq_real_smul {N : ℕ} (t : ℝ) (A : Color N) :
    frobeniusSq ((t : ℂ) • A) = t^2 * frobeniusSq A := by
  simp only [frobeniusSq, Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Finset.mul_sum, sq]

/-- The residual polynomial after removing the double zero at a vacuum. -/
def residualCoefficient {N : ℕ} (g : ℝ) (x : Positions N) (Y : Scalars N) (t : ℝ) : ℝ :=
  (4*g^2)⁻¹ * ∑ I, ∑ J, frobeniusSq (linearBracket x Y I J + (t : ℂ) • bracket (Y I) (Y J))

def quadraticCoefficient {N : ℕ} (g : ℝ) (x : Positions N) (Y : Scalars N) : ℝ :=
  (4*g^2)⁻¹ * ∑ I, ∑ J, frobeniusSq (linearBracket x Y I J)

theorem scalarPotential_shift_exact {N : ℕ} (g : ℝ) (x : Positions N) {Y : Scalars N}
    (hY : HermitianScalars Y) (t : ℝ) :
    scalarPotential g (shiftedScalars x Y t) = t^2 * residualCoefficient g x Y t := by
  rw [scalarPotential_eq_HS g (shiftedScalars_hermitian x hY t)]
  simp only [bracket_shifted, frobeniusSq_real_smul, ← Finset.mul_sum, residualCoefficient]
  ring

/-- The full HS form is the true second-order potential coefficient; this
limit is taken with no stationarity ansatz for the perturbation Y. -/
theorem scalarPotential_quadratic_limit {N : ℕ} (g : ℝ) (x : Positions N) {Y : Scalars N}
    (hY : HermitianScalars Y) :
    Tendsto (fun t : ℝ ↦ scalarPotential g (shiftedScalars x Y t) / t^2)
      (𝓝[≠] 0) (𝓝 (quadraticCoefficient g x Y)) := by
  have c : Continuous (residualCoefficient g x Y) := by
    unfold residualCoefficient frobeniusSq
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop (disch := aesop)
  have h0 : residualCoefficient g x Y 0 = quadraticCoefficient g x Y := by
    simp [residualCoefficient, quadraticCoefficient]
  rw [← h0]
  apply (c.continuousAt.continuousWithinAt.tendsto).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ (0 : ℝ) := ht
  rw [scalarPotential_shift_exact g x hY]
  field_simp

/-- True centralizer of a diagonal vacuum: exactly the matrix block support
on equal full six-vector positions, not equality of any one scalar. The
same criterion applies to finite U(N) stabilizers and to gauge generators. -/
theorem diagonal_centralizer_iff {N : ℕ} (x : Positions N) (A : Color N) :
    (∀ I, Commute (diagonalScalars x I) A) ↔ ∀ a b, x a ≠ x b → A a b = 0 := by
  constructor
  · intro h a b e
    obtain ⟨I, he⟩ := Function.ne_iff.mp e
    have hu := congrArg (fun M : Color N ↦ M a b) (h I).eq
    simp only [diagonalScalars, Matrix.diagonal_mul, Matrix.mul_diagonal] at hu
    by_contra ha
    apply he
    exact_mod_cast mul_right_cancel₀ ha (hu.trans (mul_comm _ _))
  · intro h I
    change diagonalScalars x I * A = A * diagonalScalars x I
    ext a b
    simp only [diagonalScalars, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases he : x a = x b
    · simp [he, mul_comm]
    · simp [h a b he]

#print axioms scalarPotential_quadratic_limit
#print axioms diagonal_centralizer_iff
end AdS5CFT4.Moduli

import AdS5CFT4.SUSY.ScalarReality
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith

/-! # The SU(4) congruence action preserves the genuine real scalar six
Unitary invariance alone is not sufficient (a general central U(1) need
not preserve the real form). We track both the Frobenius norm and the
Pfaffian, whose exact multiplier is det U.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Scalar
open scoped Matrix

def transform (U M : FourByFour) : FourByFour := U*M*U.transpose

def pf (M : FourByFour) : ℂ := M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2

def defect (M : FourByFour) : ℝ :=
  Complex.normSq (M 2 3 - star (M 0 1)) +
  Complex.normSq (M 1 3 + star (M 0 2)) +
  Complex.normSq (M 1 2 - star (M 0 3))

private theorem skew_entries (M : FourByFour) (h : M.transpose = -M) :
    (∀ i j, M j i = -M i j) ∧ (∀ i, M i i = 0) := by
  have h' (i j : Fin 4) : M j i = - M i j := congrFun (congrFun h i) j
  exact ⟨h', fun i ↦ by linear_combination (1/2 : ℂ) * h' i i⟩

theorem norm_pf_difference (M : FourByFour) (hsk : M.transpose = -M) :
    (M*Mᴴ).trace.re - 4*(pf M).re = 2*defect M := by
  obtain ⟨sk, diag⟩ := skew_entries M hsk
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_four, diag, sk 0 1, sk 0 2, sk 0 3, sk 1 2, sk 1 3, sk 2 3]
  simp [pf, defect, Complex.normSq_apply, Complex.star_def, Complex.mul_re]
  ring

theorem reality_pf (M : FourByFour) (hsk : M.transpose = -M) :
    Reality M ↔ (M*Mᴴ).trace.re = 4*(pf M).re := by
  have hg := norm_pf_difference M hsk
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    have hz : defect M = 0 := by simp [defect, h1,h2,h3]
    linarith
  · intro h
    have h1 := Complex.normSq_nonneg (M 2 3 - star (M 0 1))
    have h2 := Complex.normSq_nonneg (M 1 3 + star (M 0 2))
    have h3 := Complex.normSq_nonneg (M 1 2 - star (M 0 3))
    unfold defect at hg
    exact ⟨hsk, sub_eq_zero.mp (Complex.normSq_eq_zero.mp (by linarith)),
      eq_neg_of_add_eq_zero_left (Complex.normSq_eq_zero.mp (by linarith)),
      sub_eq_zero.mp (Complex.normSq_eq_zero.mp (by linarith))⟩

theorem transform_skew (U M : FourByFour) (h : M.transpose = - M) :
    (transform U M).transpose = -transform U M := by
  simp [transform, Matrix.transpose_mul, h, Matrix.mul_assoc]

theorem transform_norm (U : RGroup) (M : FourByFour) :
    ((transform U M)*(transform U M)ᴴ).trace = (M*Mᴴ).trace := by
  let A : FourByFour := U
  have hu : A ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp U.property).1
  have hT : A.transpose * A.transposeᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.transpose_mem_unitaryGroup_iff.mpr hu)
  have hU : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  change ((A*M*A.transpose)*(A*M*A.transpose)ᴴ).trace = _
  simp only [Matrix.conjTranspose_mul]
  calc
    _ = ((A * (M * (A.transpose * A.transposeᴴ) * Mᴴ)) * Aᴴ).trace := by
      simp only [Matrix.mul_assoc]
    _ = (M*Mᴴ).trace := by
      rw [hT, Matrix.mul_one, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4000 in
/-- Coordinate formula for the four-dimensional skew-Pfaffian under congruence.
The determinant is derived by ordinary Laplace expansion. -/
theorem transform_pf (A M : FourByFour) (h : M.transpose = -M) :
    pf (transform A M) = A.det * pf M := by
  obtain ⟨sk, diag⟩ := skew_entries M h
  rw [Matrix.det_succ_row_zero]
  simp only [pf, transform, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
    Matrix.det_fin_three, Matrix.submatrix_apply, diag,
    sk 0 1, sk 0 2, sk 0 3, sk 1 2, sk 1 3, sk 2 3]
  norm_num [Fin.succAbove]
  ring

theorem SU4_preserves_realSix (U : RGroup) (M : FourByFour) (h : Reality M) :
    Reality (transform U M) := by
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2
  rw [reality_pf _ (transform_skew _ _ h.1), transform_norm, transform_pf _ _ h.1,
    hdet, one_mul]
  exact (reality_pf _ h.1).mp h

#print axioms SU4_preserves_realSix
end AdS5CFT4.SUSY.Scalar

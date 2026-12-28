import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The scalar potential of four-dimensional classical N=4 SYM, in Hermitian
matrix convention. The zero set is characterized from the negative trace of
the square, not assumed as a D- or F-flatness condition. -/
noncomputable section
namespace AdS5CFT4.Moduli
open Matrix
open scoped BigOperators Matrix

abbrev Color (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev Scalars (N : ℕ) := Fin 6 → Color N

def HermitianScalars {N : ℕ} (X : Scalars N) : Prop := ∀ I, (X I).IsHermitian

def bracket {N : ℕ} (A B : Color N) : Color N := A * B - B * A

def frobeniusSq {N : ℕ} (A : Color N) : ℝ := ∑ a, ∑ b, Complex.normSq (A b a)

theorem frobeniusSq_nonneg {N : ℕ} (A : Color N) : 0 ≤ frobeniusSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

theorem frobeniusSq_eq_zero {N : ℕ} (A : Color N) : frobeniusSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have ha := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a (_ : a ∈ Finset.univ) ↦ Finset.sum_nonneg
        fun b (_ : b ∈ Finset.univ) ↦ Complex.normSq_nonneg (A b a))).mp h
    ext b a
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun b (_ : b ∈ Finset.univ) ↦ Complex.normSq_nonneg (A b a))).mp
      (ha a (Finset.mem_univ _)) b (Finset.mem_univ _))
  · rintro rfl
    simp [frobeniusSq]

theorem trace_adjoint_mul_self {N : ℕ} (A : Color N) :
    (Aᴴ * A).trace = (frobeniusSq A : ℂ) := by
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply,
    frobeniusSq, Complex.ofReal_sum, Complex.star_def]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm, Complex.mul_conj]

theorem bracket_skew {N : ℕ} {A B : Color N}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (bracket A B)ᴴ = -bracket A B := by
  simp [bracket, Matrix.conjTranspose_mul, hA.eq, hB.eq]

theorem negative_trace_bracket_square {N : ℕ} {A B : Color N}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    -(bracket A B * bracket A B).trace = (frobeniusSq (bracket A B) : ℂ) := by
  simpa only [bracket_skew hA hB, neg_mul, Matrix.trace_neg] using
    trace_adjoint_mul_self (bracket A B)

/-- Physical potential with the ordered-pair sum, including its double
counting convention and the common Yang–Mills coupling. -/
def scalarPotential {N : ℕ} (g : ℝ) (X : Scalars N) : ℝ :=
  (4 * g^2)⁻¹ * ∑ I, ∑ J, (-(bracket (X I) (X J) * bracket (X I) (X J)).trace).re

theorem scalarPotential_eq_HS {N : ℕ} (g : ℝ) {X : Scalars N} (hX : HermitianScalars X) :
    scalarPotential g X = (4*g^2)⁻¹ * ∑ I, ∑ J, frobeniusSq (bracket (X I) (X J)) := by
  simp [scalarPotential, negative_trace_bracket_square (hX _) (hX _)]

theorem scalarPotential_nonneg {N : ℕ} (g : ℝ) {X : Scalars N} (hX : HermitianScalars X) :
    0 ≤ scalarPotential g X := by
  rw [scalarPotential_eq_HS g hX]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ frobeniusSq_nonneg _)

/-- Genuine vacua at finite nonzero coupling are precisely commuting
six-tuples, with no eigenvalue distinctness assumption. -/
theorem scalarPotential_zero_iff {N : ℕ} {g : ℝ} (hg : g ≠ 0) {X : Scalars N}
    (hX : HermitianScalars X) :
    scalarPotential g X = 0 ↔ ∀ I J, Commute (X I) (X J) := by
  rw [scalarPotential_eq_HS g hX, mul_eq_zero, or_iff_right (by positivity : (4*g^2)⁻¹ ≠ 0)]
  constructor
  · intro h I J
    have hI := (Finset.sum_eq_zero_iff_of_nonneg
      (fun I (_ : I ∈ Finset.univ) ↦ Finset.sum_nonneg
        fun J (_ : J ∈ Finset.univ) ↦ frobeniusSq_nonneg (bracket (X I) (X J)))).mp h
    have hJ := (Finset.sum_eq_zero_iff_of_nonneg
      (fun J (_ : J ∈ Finset.univ) ↦ frobeniusSq_nonneg (bracket (X I) (X J)))).mp
      (hI I (Finset.mem_univ _)) J (Finset.mem_univ _)
    exact sub_eq_zero.mp ((frobeniusSq_eq_zero _).mp hJ)
  · intro h
    have hbr : ∀ I J, bracket (X I) (X J) = 0 := fun I J ↦ sub_eq_zero.mpr (h I J).eq
    simp [hbr, frobeniusSq]

#print axioms scalarPotential_zero_iff
end AdS5CFT4.Moduli

import AdS5CFT4.SUSY.OnShell
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! # Real Lorentz slice of the massless supertranslation algebra
Pauli matrices use `p⁰·1+pⁱσᵢ`; determinant is minus the metric of signature
`(-,+,+,+)`. No hidden Euclidean or higher-dimensional momentum components.
-/
noncomputable section
namespace AdS5CFT4.SUSY
open scoped Matrix

@[ext] structure FourMomentum where
  E : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def FourMomentum.square (p : FourMomentum) : ℝ := -p.E ^ 2 + p.x ^ 2 + p.y ^ 2 + p.z ^ 2

abbrev Bispinor := Matrix (Fin 2) (Fin 2) ℂ

def pauli (p : FourMomentum) : Bispinor :=
  !![↑(p.E + p.z), (p.x : ℂ) - p.y * Complex.I;
     (p.x : ℂ) + p.y * Complex.I, ↑(p.E - p.z)]

theorem pauli_det (p : FourMomentum) : (pauli p).det = -(↑p.square : ℂ) := by
  apply Complex.ext <;>
    simp [pauli, FourMomentum.square, Matrix.det_fin_two, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- Real future null momentum with `p_{α dotα} = u_α conj(u_dotα)`. -/
def realMomentum (u : Weyl) : FourMomentum where
  E := (Complex.normSq (u 0) + Complex.normSq (u 1)) / 2
  x := (u 0 * star (u 1)).re
  y := -(u 0 * star (u 1)).im
  z := (Complex.normSq (u 0) - Complex.normSq (u 1)) / 2

theorem realMomentum_pauli (u : Weyl) : pauli (realMomentum u) =
    Matrix.vecMulVec u (fun d ↦ star (u d)) := by
  ext α d
  fin_cases α <;> fin_cases d <;> apply Complex.ext <;>
    simp [pauli, realMomentum, Matrix.vecMulVec_apply, Complex.normSq_apply, Complex.star_def,
      Complex.mul_re, Complex.mul_im] <;> ring

theorem realMomentum_null (u : Weyl) : (realMomentum u).square = 0 := by
  have h := pauli_det (realMomentum u)
  rw [realMomentum_pauli, Matrix.det_fin_two] at h
  have hz := momentum_det_zero u (fun d ↦ star (u d))
  change (u 0 * star (u 0)) * (u 1 * star (u 1)) -
    (u 0 * star (u 1)) * (u 1 * star (u 0)) = _ at h
  change (u 0 * star (u 0)) * (u 1 * star (u 1)) -
    (u 0 * star (u 1)) * (u 1 * star (u 0)) = 0 at hz
  rw [hz] at h
  simpa using congrArg Complex.re h.symm

theorem realMomentum_future (u : Weyl) : 0 ≤ (realMomentum u).E := by
  exact div_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (by norm_num)

theorem realMomentum_q_qbar (u : Weyl) (α d : Fin 2) (a b : Fin 4) (Ψ : Multiplet) :
    q u α a (qbar (fun j ↦ star (u j)) d b Ψ) +
      qbar (fun j ↦ star (u j)) d b (q u α a Ψ) =
      if a = b then (pauli (realMomentum u) α d) • Ψ else 0 := by
  rw [realMomentum_pauli]
  exact q_qbar _ _ _ _ _ _ _

/-- Lorentz spin frame change in the undotted Weyl fundamental representation. -/
def spinCongruence (A P : Bispinor) : Bispinor := A * P * Aᴴ

theorem spinCongruence_det (A P : Bispinor) (hA : A.det = 1) :
    (spinCongruence A P).det = P.det := by
  simp [spinCongruence, Matrix.det_mul, Matrix.det_conjTranspose, hA]

theorem spinCongruence_comp (A B P : Bispinor) :
    spinCongruence A (spinCongruence B P) = spinCongruence (A * B) P := by
  simp [spinCongruence, Matrix.mul_assoc]

/-- Covariance is on actual real-helicity momenta, not only on their determinants. -/
theorem realMomentum_covariant (A : Bispinor) (u : Weyl) :
    pauli (realMomentum (A *ᵥ u)) = spinCongruence A (pauli (realMomentum u)) := by
  rw [realMomentum_pauli, realMomentum_pauli, spinCongruence, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul]
  congr 1
  funext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

#print axioms realMomentum_q_qbar
#print axioms realMomentum_covariant
#print axioms realMomentum_null
end AdS5CFT4.SUSY

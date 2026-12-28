import AdS5CFT4.SUSY.RMultiplet
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # The real six and its chiral Yukawa matrices
Standard orientation ε₀₁₂₃=+1. A scalar in the six is a complex antisymmetric
four-by-four matrix satisfying the complementary-conjugate reality condition.
Three independent complex entries give exactly six real parameters. Polarizing
the actual chiral matrices gives the SO(6) Clifford contraction, useful in the
SYM Yukawa coupling. None of these six indices labels a spacetime direction.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Scalar
open scoped Matrix
abbrev Three := Fin 3 → ℂ
abbrev FourByFour := Matrix (Fin 4) (Fin 4) ℂ

def pack (z : Three) : FourByFour :=
  !![ 0, z 0, z 1, z 2;
     -(z 0), 0, star (z 2), -star (z 1);
     -(z 1), -star (z 2), 0, star (z 0);
     -(z 2), star (z 1), -star (z 0), 0 ]

def scalarEmbedding : Three →ₗ[ℝ] FourByFour where
  toFun := pack
  map_add' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pack, add_comm]
  map_smul' c x := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pack, Matrix.smul_apply, Complex.real_smul]

theorem pack_injective : Function.Injective pack := by
  intro x y h
  funext i; fin_cases i
  · exact congrFun (congrFun h 0) 1
  · exact congrFun (congrFun h 0) 2
  · exact congrFun (congrFun h 0) 3

def realSix := LinearMap.range scalarEmbedding

theorem realSix_dimension : Module.finrank ℝ realSix = 6 := by
  have h := (LinearEquiv.ofInjective scalarEmbedding pack_injective).finrank_eq
  change Module.finrank ℝ scalarEmbedding.range = 6
  rw [← h]
  simp [Three, Module.finrank_pi_fintype, Complex.finrank_real_complex]

def Reality (M : FourByFour) : Prop :=
  M.transpose = -M ∧ M 2 3 = star (M 0 1) ∧ M 1 3 = -star (M 0 2) ∧ M 1 2 = star (M 0 3)

theorem pack_reality (z : Three) : Reality (pack z) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [pack, Matrix.transpose_apply]

/-- The reality equations are sufficient, as well as necessary: no hidden
independence assumption was needed for the count of six real scalar fields. -/
theorem reality_iff (M : FourByFour) : Reality M ↔ M ∈ realSix := by
  constructor
  · rintro ⟨h, h23, h13, h12⟩
    have sk (i j : Fin 4) : M j i = - M i j := congrFun (congrFun h i) j
    have diag (i : Fin 4) : M i i = 0 := by linear_combination (1/2 : ℂ) * sk i i
    refine ⟨![M 0 1, M 0 2, M 0 3], ?_⟩
    change pack _ = M
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pack, diag, sk 0 1, sk 0 2, sk 0 3, sk 1 2, sk 1 3, sk 2 3, h23, h13, h12]
  · rintro ⟨z, rfl⟩
    exact pack_reality z

def metric (x y : Three) : ℝ := ∑ a, (x a * star (y a)).re

set_option maxHeartbeats 650000 in
/-- The chiral matrices furnish an actual representation of Euclidean
six-vector Clifford contraction; juxtaposition is matrix multiplication.
It is this alternating four-flavor tensor, not an extra Lorentz vector,
that multiplies the four-dimensional gauginos in a Yukawa vertex. -/
theorem yukawa_clifford (x y : Three) :
    pack x * (pack y)ᴴ + pack y * (pack x)ᴴ = (2 * (metric x y : ℂ)) • (1 : FourByFour) := by
  apply Matrix.ext; intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_four, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [pack, Fin.sum_univ_three, metric, Complex.star_def, Complex.mul_re, Complex.mul_im] <;> ring

#print axioms reality_iff
#print axioms realSix_dimension
#print axioms yukawa_clifford
end AdS5CFT4.SUSY.Scalar

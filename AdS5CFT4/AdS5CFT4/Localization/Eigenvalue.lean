import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# The localized real Gaussian eigenvalue integral

The probability measure on each coordinate is the centered Gaussian with variance
one. Eigenvalues are integrated on the entire labelled Cartan: no Weyl-chamber
factor is included. The only physics input is the identification of the round
four-sphere observable of 4d N=4 SYM with this model. No such identification
is assumed by the mathematical statements below.
-/
open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Finset Matrix

noncomputable section
namespace AdS5CFT4.Localization

abbrev stdGaussian : Measure ℝ := gaussianReal 0 1
abbrev cartan (N : ℕ) := Fin N → ℝ
abbrev gaussianCartan (N : ℕ) : Measure (cartan N) :=
  Measure.pi (fun _ : Fin N ↦ stdGaussian)

/-- Squared Weyl determinant in the real Hermitian eigenvalue sector. -/
def weylWeight {N : ℕ} (x : cartan N) : ℝ := (Matrix.vandermonde x).det ^ 2

theorem weylWeight_differences {N} (x : cartan N) :
    weylWeight x = (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2 := by
  rw [weylWeight, Matrix.det_vandermonde]

theorem weylWeight_pos_iff {N} (x : cartan N) :
    0 < weylWeight x ↔ Function.Injective x := by
  rw [weylWeight, sq_pos_iff, Matrix.det_vandermonde_ne_zero_iff]

/-- Removing the trace does not change the Weyl determinant. -/
theorem weylWeight_shift {N} (x : cartan N) (a : ℝ) :
    weylWeight (fun i ↦ x i + a) = weylWeight x := by simp [weylWeight]

/-- Arbitrary Cartan source; Wilson insertions will use one nonzero source. -/
def sourceWeight {N} (h x : cartan N) : ℝ :=
  weylWeight x * ∏ i, Real.exp (h i * x i)

def sourceIntegral {N} (h : cartan N) : ℝ :=
  ∫ x, sourceWeight h x ∂gaussianCartan N

def partition (N : ℕ) : ℝ := sourceIntegral (0 : cartan N)

def singleSource {N} (j : Fin N) (t : ℝ) : cartan N :=
  fun i ↦ if i = j then t else 0

theorem sourceWeight_single {N} (j : Fin N) (t : ℝ) (x : cartan N) :
    sourceWeight (singleSource j t) x = weylWeight x * Real.exp (t * x j) := by
  unfold sourceWeight singleSource
  congr 1
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · simp

/-- The normalized fundamental circular loop, with exponential scale t
in unit-variance eigenvalue coordinates. Rank N is positive physically. -/
def wilson (N : ℕ) (t : ℝ) : ℝ :=
  (∑ j : Fin N, sourceIntegral (singleSource j t)) / (N * partition N)

/-- Single-variable tilted Gaussian moments are finite at every source. -/
def tiltedMoment (d : ℕ) (t : ℝ) : ℝ :=
  ∫ x : ℝ, x ^ d * Real.exp (t * x) ∂stdGaussian

theorem integrable_tiltedMoment (d : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ d * Real.exp (t * x)) stdGaussian :=
  integrable_pow_mul_exp_of_mem_interior_integrableExpSet
    (X := fun x : ℝ ↦ x) (by simp) d

theorem tiltedMoment_eq_deriv (d : ℕ) (t : ℝ) :
    tiltedMoment d t = iteratedDeriv d (fun s : ℝ ↦ Real.exp (s ^ 2 / 2)) t := by
  have h := iteratedDeriv_mgf (μ := stdGaussian) (X := fun x : ℝ ↦ x)
    (t := t) (by simp) d
  rw [mgf_fun_id_gaussianReal] at h
  simpa [tiltedMoment] using h.symm

abbrev eps {N} (p : Equiv.Perm (Fin N)) : ℝ := ((p.sign : ℤ) : ℝ)

private theorem det_rows {N} (x : cartan N) :
    (Matrix.vandermonde x).det =
      ∑ p : Equiv.Perm (Fin N), eps p * ∏ i, x i ^ (p i).val := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

def mixedTerm {N} (p q : Equiv.Perm (Fin N)) (h x : cartan N) : ℝ :=
  eps p * eps q *
    ∏ i, (x i ^ ((p i).val + (q i).val) * Real.exp (h i * x i))

theorem sourceWeight_expansion {N} (h x : cartan N) :
    sourceWeight h x = ∑ p : Equiv.Perm (Fin N), ∑ q : Equiv.Perm (Fin N),
      mixedTerm p q h x := by
  unfold sourceWeight weylWeight mixedTerm
  rw [pow_two, det_rows]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  simp only [pow_add, Finset.prod_mul_distrib]
  ring

private theorem integrable_mixedTerm {N} (p q : Equiv.Perm (Fin N)) (h : cartan N) :
    Integrable (mixedTerm p q h) (gaussianCartan N) :=
  (Integrable.fintype_prod (fun i : Fin N ↦
    integrable_tiltedMoment ((p i).val + (q i).val) (h i))).const_mul _

theorem integrable_sourceWeight {N} (h : cartan N) :
    Integrable (sourceWeight h) (gaussianCartan N) := by
  simp_rw [show sourceWeight h = fun x ↦ ∑ p : Equiv.Perm (Fin N),
    ∑ q : Equiv.Perm (Fin N), mixedTerm p q h x from funext (sourceWeight_expansion h)]
  exact integrable_finsetSum _ (fun p _ ↦ integrable_finsetSum _ (fun q _ ↦ integrable_mixedTerm p q h))

/-- Exact finite-rank generating function for unrestricted real Cartan sources:
no unproved determinant integration or saddle approximation. -/
theorem sourceIntegral_permutation_formula {N} (h : cartan N) :
    sourceIntegral h = ∑ p : Equiv.Perm (Fin N), ∑ q : Equiv.Perm (Fin N),
      eps p * eps q * ∏ i, tiltedMoment ((p i).val + (q i).val) (h i) := by
  unfold sourceIntegral
  simp_rw [sourceWeight_expansion]
  rw [integral_finsetSum _ (fun p _ ↦
    integrable_finsetSum _ (fun q _ ↦ integrable_mixedTerm p q h))]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_finsetSum _ (fun q _ ↦ integrable_mixedTerm p q h)]
  apply Finset.sum_congr rfl
  intro q _
  unfold mixedTerm
  rw [integral_const_mul]
  congr 1
  exact integral_fin_nat_prod_eq_prod (μ := fun _ : Fin N ↦ stdGaussian)
    (fun i : Fin N ↦ fun y : ℝ ↦ y ^ ((p i).val + (q i).val) * Real.exp (h i * y))

theorem partition_one : partition 1 = 1 := by
  simp [partition, sourceIntegral, sourceWeight, weylWeight]

/-- Direct U(1) model integral, in the SU(1) sector there is no fluctuating generator. -/
theorem wilson_one (t : ℝ) : wilson 1 t = Real.exp (t ^ 2 / 2) := by
  have hm := tiltedMoment_eq_deriv 0 t
  simp [tiltedMoment] at hm
  simp [wilson, partition_one, sourceIntegral, sourceWeight_single, weylWeight]
  rw [← hm]
  change (∫ x : Fin 1 → ℝ, Real.exp (t * x 0) ∂gaussianCartan 1) = _
  have hp := integral_fin_nat_prod_eq_prod (n := 1)
    (μ := fun _ : Fin 1 ↦ stdGaussian) (fun _ : Fin 1 ↦ fun y : ℝ ↦ Real.exp (t * y))
  simpa [Fin.prod_univ_one] using hp

#print axioms sourceIntegral_permutation_formula
#print axioms wilson_one

end AdS5CFT4.Localization

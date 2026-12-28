import AdS5CFT4.Localization.Planar
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Finite-rank moments of the measured eigenvalues

Differentiate a genuine Gaussian ensemble MGF (all exponential moments exist),
then the proved finite Wilson formula. No law is specified by its desired moments. -/
open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal Topology
noncomputable section
namespace AdS5CFT4.Localization

def weylMeasure (N : ℕ) : Measure (cartan N) :=
  (gaussianCartan N).withDensity (fun x ↦ ENNReal.ofReal (weylWeight x))

private lemma measurable_weyl {N} : Measurable (weylWeight (N := N)) := by
  simp_rw [show (weylWeight : cartan N → ℝ) = fun x ↦
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j-x i))^2 from funext weylWeight_differences]
  fun_prop

theorem integral_weylMeasure {N} (f : cartan N → ℝ) :
    ∫ x, f x ∂weylMeasure N = ∫ x, weylWeight x * f x ∂gaussianCartan N := by
  rw [weylMeasure, integral_withDensity_eq_integral_toReal_smul (f := fun x : cartan N ↦ ENNReal.ofReal (weylWeight x))
    (ENNReal.measurable_ofReal.comp measurable_weyl) (by simp)]
  apply integral_congr_ae
  filter_upwards with x
  change (ENNReal.ofReal (weylWeight x)).toReal * f x = _
  rw [ENNReal.toReal_ofReal (show 0 ≤ weylWeight x from sq_nonneg _)]

private theorem expSet_all {N} (j : Fin N) :
    integrableExpSet (fun x : cartan N ↦ x j) (weylMeasure N) = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, weylMeasure]
  rw [integrable_withDensity_iff_integrable_smul₀' (f := fun x : cartan N ↦ ENNReal.ofReal (weylWeight x))
    (ENNReal.measurable_ofReal.comp measurable_weyl).aemeasurable (by simp)]
  have H := integrable_sourceWeight (singleSource j t)
  refine H.congr (Eventually.of_forall (fun x ↦ ?_))
  simp only [sourceWeight_single, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (show 0 ≤ weylWeight x from sq_nonneg _)]

private theorem mgf_coordinate {N} (j : Fin N) (t : ℝ) :
    mgf (fun x : cartan N ↦ x j) (weylMeasure N) t = sourceIntegral (singleSource j t) := by
  simp only [mgf, integral_weylMeasure, sourceIntegral, sourceWeight_single]

/-- Normalized trace moment (raw unit-variance coordinates). -/
def rankMoment (N d : ℕ) : ℝ :=
  (∑ j : Fin N, ∫ x : cartan N, (x j)^d ∂weylMeasure N) / (N * partition N)

theorem rankMoment_is_wilson_derivative (N d : ℕ) :
    rankMoment N d = iteratedDeriv d (wilson N) 0 := by
  have Hw : wilson N = fun t ↦ (∑ j : Fin N, mgf (fun x : cartan N ↦ x j) (weylMeasure N) t) *
      (N * partition N)⁻¹ := by
    funext t; simp [wilson, mgf_coordinate, div_eq_mul_inv]
  have Hs (j : Fin N) : ContDiffAt ℝ d (mgf (fun x : cartan N ↦ x j) (weylMeasure N)) 0 :=
    (analyticAt_mgf (by rw [expSet_all]; simp)).contDiffAt
  rw [Hw, iteratedDeriv_mul_const_field, iteratedDeriv_fun_sum (fun j _ ↦ Hs j)]
  simp only [rankMoment, div_eq_mul_inv]
  congr 1
  apply sum_congr rfl; intro j _
  exact (iteratedDeriv_mgf_zero (by rw [expSet_all]; simp) d).symm

def rankCoeff (N k : ℕ) : ℝ := (N.choose (k+1):ℝ) / (N*k.factorial)

private theorem wilson_monomials (N : ℕ) : wilson N = fun s ↦
    ∑ k ∈ range N, rankCoeff N k * (s^(2*k) * Real.exp (s^2/2)) := by
  funext s
  rw [wilson_associated, associatedAtNeg, Finset.mul_sum, Finset.sum_div]
  apply sum_congr rfl; intro k _
  rw [rankCoeff, pow_mul]; ring

private def J (d m : ℕ) : ℝ :=
  (d.choose m:ℝ) * m.factorial * tiltedMoment (d-m) 0

private theorem gaussianMonomialDerivative (d m : ℕ) :
    iteratedDeriv d (fun s : ℝ ↦ s^m * Real.exp (s^2/2)) 0 = J d m := by
  rw [iteratedDeriv_fun_mul (f := fun s : ℝ ↦ s^m) (g := fun s ↦ Real.exp (s^2/2))
    (by fun_prop) (by fun_prop)]
  simp_rw [iteratedDeriv_fun_pow_zero, ← tiltedMoment_eq_deriv]
  by_cases hm : m≤d
  · rw [sum_eq_single m]
    · simp [J]
    · intro i _ hi; simp [hi]
    · simp [hm]
  · rw [sum_eq_zero]
    · simp [J, Nat.choose_eq_zero_of_lt (by omega : d<m)]
    · intro i hi
      have ht := mem_range_succ_iff.mp hi
      simp [show i≠m by omega]

/-- Exact all-degree, all-rank moment: a finite Gaussian/binomial convolution. -/
theorem rankMoment_finite (N d : ℕ) :
    rankMoment N d = ∑ k ∈ range N, rankCoeff N k *
        ((d.choose (2*k):ℝ) * (2*k).factorial * tiltedMoment (d-2*k) 0) := by
  rw [rankMoment_is_wilson_derivative, wilson_monomials, iteratedDeriv_fun_sum]
  · apply sum_congr rfl; intro k _
    rw [iteratedDeriv_const_mul_field, gaussianMonomialDerivative, J]
  · intro k _; fun_prop

/-- At fixed degree the nominal rank-sized polynomial truncates once k>d/2;
conversely a small rank contributes no extra k≥N because of its explicit binomial. -/
theorem rankMoment_cutoff (N d : ℕ) :
    rankMoment N d = ∑ k ∈ range (d/2+1), rankCoeff N k *
       ((d.choose (2*k):ℝ) * (2*k).factorial * tiltedMoment (d-2*k) 0) := by
  rw [rankMoment_finite]
  let f := fun k ↦ rankCoeff N k * ((d.choose (2*k):ℝ) * (2*k).factorial * tiltedMoment (d-2*k) 0)
  change ∑ k ∈ range N, f k = ∑ k ∈ range (d/2+1), f k
  by_cases h : N ≤ d/2+1
  · apply sum_subset (range_mono h)
    intro k _ hk
    have a := not_lt.mp (mt mem_range.mpr hk)
    simp [f, rankCoeff, Nat.choose_eq_zero_of_lt (by omega : N<k+1)]
  · symm; apply sum_subset (range_mono (by omega))
    intro k _ hk
    have a := not_lt.mp (mt mem_range.mpr hk)
    simp [f, Nat.choose_eq_zero_of_lt (by omega : d<2*k)]

#print axioms rankMoment_cutoff
end AdS5CFT4.Localization

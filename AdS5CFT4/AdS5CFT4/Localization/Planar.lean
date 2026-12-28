import AdS5CFT4.Localization.LaguerreWilson
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Choose.Bounds

/-! # Uniform summability in the 't Hooft limit

The starting point is the finite-rank localized Wilson integral. We derive the
finite generalized Laguerre formula, then take the limit of the full analytic
observable (not merely each coefficient of a formal genus expansion). -/
open Filter Finset
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization

private theorem hockey (N k : ℕ) :
    ∑ j ∈ range N, j.choose k = N.choose (k+1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih, Nat.choose_succ_succ]; exact Nat.add_comm _ _

private theorem paddedLaguerre {N} (j : Fin N) (u : ℝ) :
    (laguerre j).eval (-u) = ∑ k ∈ range N, ((j:ℕ).choose k : ℝ)*u^k/k.factorial := by
  rw [laguerre_negative]
  apply sum_subset (range_mono (by omega))
  intro k _ hk
  simp only [mem_range, not_lt] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega : (j:ℕ)<k)]; simp

/-- L^(1)_{N-1}(-u) in explicit (nonnegative at u≥0) coefficient convention. -/
def associatedAtNeg (N : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ range N, (N.choose (k+1) : ℝ)*u^k/k.factorial

theorem orbital_polynomial_sum (N : ℕ) (u : ℝ) :
    (∑ j : Fin N, (laguerre j).eval (-u)) = associatedAtNeg N u := by
  simp_rw [paddedLaguerre]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_div, ← sum_mul, Fin.sum_univ_eq_sum_range (fun j ↦ (j.choose k : ℝ)) N]
  have H : (∑ j ∈ range N, (j.choose k : ℝ)) = (N.choose (k+1) : ℝ) := by
    exact_mod_cast hockey N k
  rw [H]

/-- Exact QFT-localized U(N) fundamental half-BPS loop: Gaussian exponential
times a degree N−1 associated Laguerre polynomial, divided by N. -/
theorem wilson_associated (N : ℕ) (t : ℝ) :
    wilson N t = Real.exp (t^2/2) * associatedAtNeg N (t^2) / N := by
  rw [wilson_finite_laguerre, orbital_polynomial_sum]

/-- In unit-variance Gaussian coordinates the physical source satisfies
t²=λ/(4N); u below denotes λ/4. -/
def planarRankTerm (N k : ℕ) (u : ℝ) : ℝ :=
  (N.choose (k+1) : ℝ)*(1/(N:ℝ))^(k+1) *u^k / k.factorial

def besselRatio (u : ℝ) : ℝ := ∑' k : ℕ, u^k / ((k.factorial:ℝ)*(k+1).factorial)

private theorem termTsum (N : ℕ) (u : ℝ) :
    ∑' k, planarRankTerm N k u = ∑ k ∈ range N, planarRankTerm N k u := by
  apply tsum_eq_sum
  intro k hk
  simp only [mem_range, not_lt] at hk
  simp [planarRankTerm, Nat.choose_eq_zero_of_lt (by omega : N<k+1)]

theorem wilson_scaled_tsum (N : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    wilson N (Real.sqrt (u/N)) =
      Real.exp ((u/N)/2) * ∑' k, planarRankTerm N k u := by
  rw [wilson_associated, Real.sq_sqrt (div_nonneg hu (Nat.cast_nonneg _)), termTsum, associatedAtNeg,
    mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl; intro k _
  unfold planarRankTerm
  rw [pow_succ, div_pow]
  ring

theorem planarRankTerm_tendsto (k : ℕ) (u : ℝ) :
    Tendsto (fun N ↦ planarRankTerm N k u) atTop
      (𝓝 (u^k / ((k.factorial:ℝ)*(k+1).factorial))) := by
  have h : Tendsto (fun N : ℕ ↦ (N:ℝ)*(1/N)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
  have h' := ProbabilityTheory.tendsto_choose_mul_pow_atTop (k+1) h
  have hx := (h'.mul_const (u^k)).div_const (k.factorial : ℝ)
  have he : 1^(k+1) / ((k+1).factorial:ℝ) * u^k / k.factorial =
      u^k/(k.factorial*(k+1).factorial:ℝ) := by simp; ring
  rw [he] at hx
  exact hx

private theorem rankTerm_bound (N k : ℕ) (u : ℝ) (hN : 0<N) (hu : 0≤u) :
    ‖planarRankTerm N k u‖ ≤ u^k/k.factorial := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have H : (N.choose (k+1):ℝ) * (1/(N:ℝ))^(k+1) ≤ 1 := by
    calc
      _ ≤ (N:ℝ)^(k+1)*(1/(N:ℝ))^(k+1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.choose_le_pow N (k+1)
      _ = 1 := by rw [←mul_pow]; field_simp; simp
  have Hp : 0 ≤ planarRankTerm N k u := by unfold planarRankTerm; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg Hp, planarRankTerm]
  exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right H (pow_nonneg hu k))
    (Nat.cast_nonneg _)

/-- Fixed 't Hooft λ=4u: the all-orders normalized Wilson-loop limit
is the entire series of 2 I₁(√λ)/√λ (continued to 1 at λ=0). -/
theorem wilson_planar_limit (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ wilson N (Real.sqrt (u/N))) atTop (𝓝 (besselRatio u)) := by
  have hseries : Tendsto (fun N : ℕ ↦ ∑' k, planarRankTerm N k u) atTop (𝓝 (besselRatio u)) := by
    apply tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial u) (fun k ↦ planarRankTerm_tendsto k u)
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact fun k ↦ rankTerm_bound N k u hN hu
  have hs : Tendsto (fun N : ℕ ↦ Real.exp ((u/(N:ℝ))/2)) atTop (𝓝 1) := by
    have h := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul u).div_const 2
    simpa [← div_eq_mul_inv] using h.rexp
  simpa only [wilson_scaled_tsum _ u hu, one_mul] using hs.mul hseries

@[simp] theorem besselRatio_zero : besselRatio 0 = 1 := by
  rw [besselRatio, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

#print axioms wilson_associated
#print axioms wilson_planar_limit

end AdS5CFT4.Localization

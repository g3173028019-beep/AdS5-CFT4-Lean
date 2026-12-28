import AdS5CFT4.Localization.Semicircle
import AdS5CFT4.Localization.Center

/-! # From the actual finite-N circular loop to the Wigner density observable
Prove equality of the limiting observable to the exponential tested on the
continuous semicircle, including uniform integration of the exponential series.
This does not assert almost sure convergence of individual eigenvalue samples. -/
open MeasureTheory Real Filter
open scoped Interval Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization

private def spectralCoeff (s : ℝ) (n : ℕ) : ℝ :=
  (s^n/(n.factorial:ℝ)) * semicircle (fun y ↦ y^n)

private theorem coeff_hasSum (s : ℝ) :
    HasSum (spectralCoeff s) (semicircle (fun y ↦ Real.exp (s*y))) := by
  let F := fun (n : ℕ) (y : ℝ) ↦ √(4-y^2) * ((s*y)^n/(n.factorial:ℝ))
  let b := fun n : ℕ ↦ 2*((2*|s|)^n/(n.factorial:ℝ))
  have hbound (n : ℕ) (y : ℝ) (hy : y ∈ Set.uIoc (-2:ℝ) 2) : ‖F n y‖ ≤ b n := by
    have hy' := (Set.uIoc_of_le (by norm_num : (-2:ℝ)≤2) ▸ hy)
    have habs : |y| ≤ 2 := abs_le.mpr ⟨hy'.1.le,hy'.2⟩
    have hroot : √(4-y^2) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith [sq_nonneg y]⟩
    simp only [F, b, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ n.factorial), abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul hroot _ (by positivity) (by norm_num)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  have hb : Summable b := (Real.summable_pow_div_factorial (2*|s|)).mul_left 2
  have he (y : ℝ) : HasSum (fun n ↦ (s*y)^n/(n.factorial:ℝ)) (Real.exp (s*y)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (a := (-2:ℝ)) (b := 2)
    (μ := volume) (F := F) (f := fun y ↦ √(4-y^2)*Real.exp (s*y)) (fun n _ ↦ b n)
    (fun n ↦ by dsimp [F]; fun_prop) (fun n ↦ Filter.Eventually.of_forall (fun y hy ↦ hbound n y hy))
    (Filter.Eventually.of_forall (fun _ _ ↦ hb)) (by apply Continuous.intervalIntegrable; fun_prop)
    (Filter.Eventually.of_forall (fun y _ ↦ (he y).mul_left (√(4-y^2))))
  have hcoef (n : ℕ) : spectralCoeff s n =
      (1/(2*π)) * ∫ y in (-2:ℝ)..2, F n y := by
    have hF (y : ℝ) : F n y = s^n/n.factorial * (√(4-y^2)*y^n) := by
      simp only [F,mul_pow]; ring
    simp_rw [hF]
    rw [intervalIntegral.integral_const_mul]
    unfold spectralCoeff semicircle
    ring
  simpa only [funext hcoef, semicircle] using h.mul_left (1/(2*π))

private theorem planarSeries_summable (s : ℝ) :
    Summable (fun k : ℕ ↦ (s^2)^k / ((k.factorial:ℝ)*(k+1).factorial)) := by
  refine (Real.summable_pow_div_factorial (s^2)).of_nonneg_of_le (fun k ↦ by positivity) ?_
  intro k
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply le_mul_of_one_le_right (by positivity)
  exact_mod_cast Nat.factorial_pos (k+1)

theorem semicircle_laplace (s : ℝ) :
    semicircle (fun y ↦ Real.exp (s*y)) = besselRatio (s^2) := by
  have he (k : ℕ) : spectralCoeff s (2*k) =
      (s^2)^k / ((k.factorial:ℝ)*(k+1).factorial) := by
    rw [spectralCoeff, semicircle_even_moment, pow_mul]
    field_simp (disch := positivity)
  have ho (k : ℕ) : spectralCoeff s (2*k+1) = 0 := by
    rw [spectralCoeff, semicircle_odd_moment, mul_zero]
  have hs : HasSum (fun k ↦ spectralCoeff s (2*k)) (besselRatio (s^2)) := by
    simp only [he,besselRatio]
    exact (planarSeries_summable s).hasSum
  have hz : HasSum (fun k ↦ spectralCoeff s (2*k+1)) 0 := by
    simp only [ho]
    exact hasSum_zero
  simpa using (coeff_hasSum s).unique (hs.even_add_odd hz)

theorem wilson_planar_semicircle (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ wilson N (Real.sqrt (u/N))) atTop
      (𝓝 (semicircle fun y ↦ Real.exp (√u*y))) := by
  rw [semicircle_laplace, Real.sq_sqrt hu]
  exact wilson_planar_limit _ hu

theorem wilsonSU_planar_semicircle (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ wilsonSU N (Real.sqrt (u/N))) atTop
      (𝓝 (semicircle fun y ↦ Real.exp (√u*y))) := by
  have h0 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul u
  have h1 := ((h0.neg.div_const 2).mul tendsto_one_div_atTop_nhds_zero_nat).rexp
  have hm : Tendsto (fun N : ℕ ↦ Real.exp (-(u/(N:ℝ))/(2*N))) atTop (𝓝 1) := by
    convert h1 using 1
    · ext N; congr 1; ring
    · simp
  have he := hm.mul (wilson_planar_semicircle u hu)
  rw [one_mul] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [wilsonSU_factor N hN, Real.sq_sqrt (div_nonneg hu (Nat.cast_nonneg _))]

#print axioms semicircle_laplace
#print axioms wilsonSU_planar_semicircle
end AdS5CFT4.Localization

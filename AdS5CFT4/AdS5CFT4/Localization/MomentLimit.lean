import AdS5CFT4.Localization.SpectralMoments
import AdS5CFT4.Localization.SemicircleLoop

/-! # Convergence of every actual normalized single-trace eigenvalue moment -/
open Filter Finset MeasureTheory
open scoped BigOperators Topology
noncomputable section
namespace AdS5CFT4.Localization

/-- Actual empirical spectral trace moment in Wigner scaling y=x/√N. -/
def scaledMoment (N d : ℕ) : ℝ :=
  (∑ j : Fin N, ∫ x : cartan N, (x j / Real.sqrt N)^d ∂weylMeasure N)/(N * partition N)

theorem scaledMoment_eq (N d : ℕ) : scaledMoment N d = rankMoment N d / (Real.sqrt N)^d := by
  unfold scaledMoment rankMoment
  simp_rw [div_pow, integral_div, ← Finset.sum_div]; ring

private theorem rankCoeff_scale (N k d : ℕ) (hN : 0<N) (hk : 2*k≤d) :
    rankCoeff N k/(Real.sqrt N)^d =
      planarRankTerm N k 1 * ((Real.sqrt N)⁻¹)^(d-2*k) := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hr : Real.sqrt N ≠ 0 := by positivity
  have he : (Real.sqrt N)^d = (N:ℝ)^k * (Real.sqrt N)^(d-2*k) := by
    calc
      _ = (Real.sqrt N)^(2*k+(d-2*k)) := by congr 1; omega
      _ = _ := by rw [pow_add, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [rankCoeff, planarRankTerm, he, one_pow, mul_one, inv_pow, pow_succ, div_pow]
  field_simp; simp

private def contraction (d k : ℕ) : ℝ :=
  (d.choose (2*k):ℝ) * (2*k).factorial * tiltedMoment (d-2*k) 0

private theorem scaledMoment_decomp (N d : ℕ) (hN : 0<N) :
    scaledMoment N d = ∑ k ∈ range (d/2+1), planarRankTerm N k 1 *
       ((Real.sqrt N)⁻¹)^(d-2*k) * contraction d k := by
  rw [scaledMoment_eq, rankMoment_cutoff, Finset.sum_div]
  apply sum_congr rfl; intro k hk
  have hk' := mem_range_succ_iff.mp hk
  rw [← rankCoeff_scale N _ _ hN (by omega)]
  unfold contraction; ring

private theorem limit_contractions (d : ℕ) :
    Tendsto (fun N : ℕ ↦ scaledMoment N d) atTop
      (𝓝 (∑ k ∈ range (d/2+1), (1/((k.factorial:ℝ)*(k+1).factorial)) *
        (0:ℝ)^(d-2*k) * contraction d k)) := by
  have hr : Tendsto (fun N : ℕ ↦ (Real.sqrt N)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have he : ∀ k, Tendsto (fun N : ℕ ↦
      planarRankTerm N k 1 * ((Real.sqrt N)⁻¹)^(d-2*k) * contraction d k) atTop
      (𝓝 (1/((k.factorial:ℝ)*(k+1).factorial) * (0:ℝ)^(d-2*k) * contraction d k)) := by
    intro k
    simpa only [one_pow] using ((planarRankTerm_tendsto k 1).mul (hr.pow (d-2*k))).mul_const
      (contraction d k)
  refine (tendsto_finsetSum _ (fun k _ ↦ he k)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (scaledMoment_decomp N d hN).symm

/-- All even measured empirical moments converge to the corresponding
integral against the normalized semicircle density; only one contraction survives. -/
theorem even_rankMoment_semicircle (p : ℕ) :
    Tendsto (fun N : ℕ ↦ scaledMoment N (2*p)) atTop
      (𝓝 (semicircle fun y ↦ y^(2*p))) := by
  have h := limit_contractions (2*p)
  rw [sum_eq_single p] at h
  · rw [semicircle_even_moment]
    simpa [contraction, div_eq_mul_inv, mul_comm, mul_left_comm] using h
  · intro k hk hkp
    have hk' := mem_range_succ_iff.mp hk
    have hlt : 0 < 2*p - 2*k := by omega
    simp [zero_pow hlt.ne']
  · simp

private theorem gaussianOdd (p : ℕ) : tiltedMoment (2*p+1) 0 = 0 := by
  induction p with
  | zero => simp [tiltedMoment_one]
  | succ p ih =>
    rw [show 2*(p+1)+1=2*p+1+2 by omega,tiltedMoment_recurrence,ih]; ring

/-- Odd moments vanish at every finite rank, not just in the limit. -/
theorem odd_rankMoment_zero (N p : ℕ) : scaledMoment N (2*p+1)=0 := by
  rw [scaledMoment_eq, rankMoment_cutoff]
  have hz (k : ℕ) (hk : k ∈ range ((2*p+1)/2+1)) :
      tiltedMoment (2*p+1-2*k) 0 = 0 := by
    have hk' := mem_range_succ_iff.mp hk
    rw [show 2*p+1-2*k=2*(p-k)+1 by omega, gaussianOdd]
  rw [sum_eq_zero (fun k hk ↦ by rw [hz k hk]; ring), zero_div]

theorem rankMoment_semicircle (d : ℕ) :
    Tendsto (fun N : ℕ ↦ scaledMoment N d) atTop (𝓝 (semicircle fun y ↦ y^d)) := by
  rcases Nat.even_or_odd' d with ⟨k, h | h⟩
  · subst d; exact even_rankMoment_semicircle k
  · subst d; simp only [odd_rankMoment_zero, semicircle_odd_moment]
    exact tendsto_const_nhds

#print axioms rankMoment_semicircle
end AdS5CFT4.Localization

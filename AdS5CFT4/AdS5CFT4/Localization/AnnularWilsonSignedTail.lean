import AdS5CFT4.Localization.AnnularWilsonModes
/-! # Uniform real signed-source tail
A Wilson circle and an oppositely oriented circle use real sources
of different signs. The actual finite-rank polynomial coefficients
are bounded in absolute value by the same positive matrix moments,
so the previously established cutoff-independent tail remains valid. -/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.Annular

theorem abs_coeff(u:ℝ)(p:ℕ):|expCoeff u p|=expCoeff |u| p:=by
  simp only [expCoeff,abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p.factorial)]

theorem abs_pair(n:ℕ)(u v:ℝ)(z:ℕ×ℕ):
    |coefficientPair n u v z|=coefficientPair n |u| |v| z:=by
  simp only [coefficientPair,abs_mul,abs_coeff,abs_of_nonneg (connected_nonnegative n z.1 z.2)]

theorem partial_signed_tail(n K D:ℕ)(KD:K≤D)(u v:ℝ):
    |partialWilson n D u v-partialWilson n K u v|≤partialWilson n D |u| |v|-partialWilson n K |u| |v|:=by
  let A:Finset (ℕ×ℕ):=range D×ˢrange D
  let B:Finset (ℕ×ℕ):=range K×ˢrange K
  have H:B⊆A:=product_subset_product (range_mono KD) (range_mono KD)
  simp only [partial_sum]
  change |(∑z∈A,coefficientPair n u v z)-(∑z∈B,coefficientPair n u v z)|≤
    (∑z∈A,coefficientPair n |u| |v| z)-(∑z∈B,coefficientPair n |u| |v| z)
  rw [←sum_sdiff H,add_sub_cancel_right,←sum_sdiff H,add_sub_cancel_right]
  simpa only [abs_pair] using abs_sum_le_sum_abs (coefficientPair n u v) (A\B)

theorem fixed_signed_tail(n K:ℕ)(u v:ℝ):
    |wilsonConnected n u v-partialWilson n K u v|≤wilsonConnected n |u| |v|-partialWilson n K |u| |v|:=by
  have A:=((fixed_rank_wilson_limit n u v).sub_const (partialWilson n K u v)).abs
  have B:=(fixed_rank_wilson_limit n |u| |v|).sub_const (partialWilson n K |u| |v|)
  apply le_of_tendsto_of_tendsto A B
  filter_upwards [eventually_ge_atTop K] with D H
  exact partial_signed_tail n K D H u v

theorem uniform_signed_tail(n K:ℕ)(u v:ℝ):
    |wilsonConnected n u v-partialWilson n K u v|≤((2:ℝ)^K)⁻¹*tailCap |u| |v|:=
  (fixed_signed_tail n K u v).trans (uniform_wilson_tail n K (abs_nonneg u) (abs_nonneg v)).2

theorem abs_mode_term(u:ℝ)(d:ℤ)(p:ℕ):|modeTerm u d p|=modeTerm |u| d p:=by
  simp only [modeTerm,abs_mul,abs_coeff,abs_of_nonneg (walk_nonnegative p d)]
theorem mode_summable_real(u:ℝ)(d:ℤ):Summable (modeTerm u d):=
  Summable.of_norm_bounded (mode_summable (abs_nonneg u) d) (fun p↦by rw [Real.norm_eq_abs,abs_mode_term])

theorem mode_partial_real(u:ℝ)(d:ℤ):
    Tendsto (fun D:ℕ↦modePartial D u d) atTop (𝓝 (angularMode u d)):=by
  simp_rw [mode_partial_eq]
  exact (mode_summable_real u d).hasSum.tendsto_sum_nat

theorem partial_angular_abs(D:ℕ)(u:ℝ)(d:ℤ):
    |modePartial D u d|≤angularMode |u| d:=by
  rw [mode_partial_eq]
  calc
    _ ≤ ∑p∈range D,|modeTerm u d p|:=abs_sum_le_sum_abs _ _
    _=modePartial D |u| d:=by rw [mode_partial_eq];simp_rw [abs_mode_term]
    _≤_ := (mode_partial_bound (abs_nonneg u) D d).2

theorem angular_abs(u:ℝ)(d:ℤ):|angularMode u d|≤angularMode |u| d:=by
  exact le_of_tendsto_of_tendsto' (mode_partial_real u d).abs tendsto_const_nhds
    (fun D↦partial_angular_abs D u d)

theorem cylinder_mode_abs(u v:ℝ)(k:ℕ):|cylinderMode u v k|≤cylinderMode |u| |v| k:=by
  unfold cylinderMode
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(k:ℝ)+1)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (angular_abs u _) (by positivity))
    (angular_abs v _) (abs_nonneg _) (by have P:=angular_mode_nonnegative (abs_nonneg u) (k+1:ℕ);positivity)

theorem cylinder_mode_summable_real(u v:ℝ):Summable (cylinderMode u v):=
  Summable.of_norm_bounded (cylinder_mode_summable (abs_nonneg u) (abs_nonneg v))
    (fun k↦by rw [Real.norm_eq_abs];exact cylinder_mode_abs u v k)

#print axioms uniform_signed_tail
#print axioms cylinder_mode_summable_real
end AdS5CFT4.Localization.Annular

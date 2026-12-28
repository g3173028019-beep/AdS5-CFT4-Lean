import AdS5CFT4.Localization.SchurGasSpacedHot
import AdS5CFT4.Localization.SchurGasExteriorPauli
import AdS5CFT4.Localization.SchurGasExteriorMeasure
/-! Fixed finite rank and all exterior charges: an actual ensemble
squeeze. Nearly all of the normalized measure lies in spaced
occupations as the nome tends to one, and precisely there the
full antisymmetric line norm attains its binomial upper bound.
No joint large-N limit or Boltzmann ansatz. -/
noncomputable section
open Finset Filter Real Complex
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas

def exteriorNumerator(n k:ℕ)(r:ℝ):ℝ:=∑'a:Fin n→ℤ,occupation r a*exteriorCount a k

theorem numerator_squeeze(n k:ℕ){r:ℝ}(R:0<r)(R1:r<1):
    (n.choose k:ℝ)*spacedPartition n r ≤ exteriorNumerator n k r ∧
      exteriorNumerator n k r ≤ (n.choose k:ℝ)*rawPartition n r:=by
  let f: (Fin n→ℤ)→ℝ:=fun a=>occupation r a*exteriorCount a k
  have S:Summable f:=Summable.of_nonneg_of_le
    (fun a=>mul_nonneg (occupation_nonneg R a) (Nat.cast_nonneg _))
    (fun a=>mul_le_mul_of_nonneg_left (by exact_mod_cast exterior_count_bound a k) (occupation_nonneg R a))
    ((occupation_summable n R R1).mul_right (n.choose k:ℝ))
  unfold exteriorNumerator spacedPartition rawPartition
  rw [←tsum_mul_left,←tsum_mul_left]
  constructor
  · apply ((spaced_summable n R R1).mul_left _).tsum_le_tsum _ S
    intro a
    by_cases A:spaced a
    · unfold f;rw [dilute_count A.1 A.2]
      simp [spacedOccupation,A,mul_comm]
    · simp [spacedOccupation,A,f]
      exact mul_nonneg (occupation_nonneg R a) (Nat.cast_nonneg _)
  · apply S.tsum_le_tsum _ ((occupation_summable n R R1).mul_left _)
    intro a
    rw [mul_comm (n.choose k:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast exterior_count_bound a k) (occupation_nonneg R a)

theorem hot_exterior_num(n k:ℕ):
    Tendsto (fun b:ℝ=>b^n*exteriorNumerator n k (Real.exp (-b)))
      (𝓝[>] 0) (𝓝 ((n.choose k:ℝ)*(Real.pi/4)^n)):=by
  have L: Tendsto (fun b:ℝ=>(n.choose k:ℝ)*(b^n*spacedPartition n (Real.exp (-b))))
    (𝓝[>] 0) (𝓝 ((n.choose k:ℝ)*(Real.pi/4)^n)):=(hot_spaced_partition n).const_mul _
  have U: Tendsto (fun b:ℝ=>(n.choose k:ℝ)*(b^n*rawPartition n (Real.exp (-b))))
    (𝓝[>] 0) (𝓝 ((n.choose k:ℝ)*(Real.pi/4)^n)):=(hot_raw_partition n).const_mul _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L U
  · filter_upwards [self_mem_nhdsWithin] with b B
    have B':0<b:=B
    have H:=mul_le_mul_of_nonneg_left (numerator_squeeze n k (hot_r_pos b) (hot_r_lt B')).1 (pow_nonneg B'.le n)
    convert H using 1 <;> ring
  · filter_upwards [self_mem_nhdsWithin] with b B
    have B':0<b:=B
    have H:=mul_le_mul_of_nonneg_left (numerator_squeeze n k (hot_r_pos b) (hot_r_lt B')).2 (pow_nonneg B'.le n)
    convert H using 1 <;> ring

theorem hot_exterior_mean(n k:ℕ):
    Tendsto (fun b:ℝ=>exteriorMean n k (Real.exp (-b))) (𝓝[>] 0) (𝓝 (n.choose k:ℝ)):=by
  have P:((Real.pi/4)^n:ℝ)≠0:=by positivity
  have H:=(hot_exterior_num n k).div (hot_raw_partition n) P
  rw [mul_div_cancel_right₀ _ P] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with b B
  have Q:(b^n:ℝ)≠0:=pow_ne_zero _ (show 0<b from B).ne'
  change b^n*exteriorNumerator n k (Real.exp (-b))/(b^n*rawPartition n (Real.exp (-b)))=_
  rw [mul_div_mul_left _ _ Q]
  rfl

theorem hot_exterior_measured(n k:ℕ):
    Tendsto (fun b:ℝ=>exteriorRatio n k (Real.exp (-b))) (𝓝[>] 0) (𝓝 (n.choose k:ℂ)):=by
  have H:=Complex.continuous_ofReal.continuousAt.tendsto.comp (hot_exterior_mean n k)
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with b B
  rw [exterior_ratio n k _ (hot_r_pos b) (hot_r_lt (show 0<b from B))]
  rfl

#print axioms numerator_squeeze
#print axioms hot_exterior_measured
end AdS5CFT4.Localization.SchurGas

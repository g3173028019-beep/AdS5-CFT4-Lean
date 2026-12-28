import AdS5CFT4.Localization.DGWBorelLargeOrder
/-! The exact Borel Taylor radius, including every boundary point on
the real axis. No continuation along the negative pole is assigned. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.DGWRankPolynomial

theorem Cb_one_le(k a:ℕ):1≤Cb k a:=by
  unfold Cb
  exact_mod_cast (Nat.succ_le_of_lt (Nat.choose_pos (show a≤k+a by omega)))

theorem scaled_abs_bound(n k:ℕ){t:ℝ}(T:1≤|t|):
    |TaylorCoeff n k/(((-1:ℝ)^k)*Cb k (2*n))|≤|TaylorCoeff n k*t^k|:=by
  simp only [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos (Cb_pos _ _)]
  calc
    _≤|TaylorCoeff n k|:=div_le_self (abs_nonneg _) (Cb_one_le _ _)
    _≤_:=le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ T)

theorem no_B_series_outside {n:ℕ}(N:2≤n){t:ℝ}(T:1≤|t|):
    ¬Summable (fun k↦TaylorCoeff n k*t^k):=by
  intro H
  have L:0 < |(Q n).eval (-1)| :=abs_pos.mpr (Q_at_minus_one_negative N).ne
  have A:=(Tcoeff_scaled N).abs
  have P:=H.tendsto_atTop_zero.abs
  have C:Tendsto (fun k:ℕ↦|TaylorCoeff n k/(((-1:ℝ)^k)*Cb k (2*n))|) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using P)
      (fun _↦abs_nonneg _) (fun k↦scaled_abs_bound n k T)
  exact L.ne (tendsto_nhds_unique A C).symm

theorem B_series_iff {n:ℕ}(N:2≤n)(t:ℝ):
    Summable (fun k↦TaylorCoeff n k*t^k)↔ |t|<1:=by
  constructor
  · intro H
    by_contra E
    exact no_B_series_outside N (le_of_not_gt E) H
  · intro T;exact (actual_B_series N T).summable

#print axioms B_series_iff
end AdS5CFT4.Localization.DGWRankPolynomial

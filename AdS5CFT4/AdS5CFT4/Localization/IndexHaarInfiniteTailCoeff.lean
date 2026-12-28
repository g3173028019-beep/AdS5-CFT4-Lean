import AdS5CFT4.Localization.IndexHaarInfiniteTailPoint

/-! The boosted tail stays inside a fixed strict confined chamber.
Only the ordinary absolutely summable coefficient tail is used to
choose its boost; no rank-dependent cutoff is needed. -/
namespace AdS5CFT4.Localization.IndexHaarStable
open Finset Real Filter
open scoped Topology
noncomputable section

def total(c:ℕ→ℝ):ℝ:=∑'i,|c i|
def remaining(c:ℕ→ℝ)(K:ℕ):ℝ:=total c-(∑i∈range K,|c i|)

theorem remaining_nonneg(c:ℕ→ℝ)(H:Summable (fun i=>|c i|))(K:ℕ):
    0 ≤ remaining c K:=sub_nonneg.mpr (H.sum_le_tsum _ (fun _ _=>abs_nonneg _))

theorem remaining_zero(c:ℕ→ℝ)(H:Summable (fun i=>|c i|)):
    Tendsto (remaining c) atTop (𝓝 0):=by
  have J: Tendsto (fun K:ℕ=>total c-∑i∈range K,|c i|) atTop (𝓝 (total c-total c)):=
    tendsto_const_nhds.sub H.hasSum.tendsto_sum_nat
  change Tendsto (fun K:ℕ=>total c-∑i∈range K,|c i|) atTop (𝓝 0)
  simpa only [sub_self] using J

theorem tail_mass_bound(c:ℕ→ℝ)(H:Summable (fun i=>|c i|)){K L:ℕ}(E:K ≤ L):
    (∑i∈Ico K L,|c i|) ≤ remaining c K:=by
  have H1:=H.sum_le_tsum (range L) (fun _ _=>abs_nonneg _)
  rw [←sum_range_add_sum_Ico _ E] at H1
  unfold remaining total
  linarith

theorem tail_single_bound(c:ℕ→ℝ)(H:Summable (fun i=>|c i|)){K i:ℕ}(E:K ≤ i):
    |c i| ≤ remaining c K:=by
  apply le_trans _ (tail_mass_bound c H (show K ≤ i+1 by omega))
  exact single_le_sum (f:=fun j=>|c j|) (fun _ _=>abs_nonneg _) (mem_Ico.mpr ⟨E,by omega⟩)

theorem boosted_nonneg(c:ℕ→ℝ)(K:ℕ){δ:ℝ}(D:0<δ)(i:ℕ):0 ≤ boosted c K δ i:=by
  unfold boosted absCoeff
  split_ifs <;> positivity

theorem boosted_bound(c:ℕ→ℝ)(H:Summable (fun i=>|c i|))(K:ℕ)
    {q q' δ:ℝ}(Q:∀i,|c i| ≤ q)(QQ:q ≤ q')
    (D:0<δ)(D1:δ ≤ 1)(D2:2*δ ≤ q')(R:remaining c K ≤ δ^2)(i:ℕ):
    |boosted c K δ i| ≤ q':=by
  rw [abs_of_nonneg (boosted_nonneg c K D i)]
  unfold boosted absCoeff
  by_cases E:i<K
  · rw [if_pos E,mul_one]
    exact (Q i).trans QQ
  · rw [if_neg E]
    have A:|c i| ≤ δ^2:=(tail_single_bound c H (le_of_not_gt E)).trans R
    calc
      _ ≤ δ^2*(1+δ⁻¹):=mul_le_mul_of_nonneg_right A (by positivity)
      _=δ^2+δ:=by field_simp [D.ne']
      _ ≤ 2*δ:=by nlinarith [mul_nonneg D.le (sub_nonneg.mpr D1)]
      _ ≤ _:=D2

theorem boosted_sum(c:ℕ→ℝ)(H:Summable (fun i=>|c i|)){K L:ℕ}(E:K ≤ L)
    {δ:ℝ}(D:0<δ)(R:remaining c K ≤ δ^2):
    (∑i∈range L,|boosted c K δ i|) ≤ total c+δ:=by
  have A:(∑i∈range L,|boosted c K δ i|)=(∑i∈range L,|c i|)+(∑i∈Ico K L,|c i|)/δ:=by
    simp_rw [abs_of_nonneg (boosted_nonneg c K D _)]
    rw [←sum_range_add_sum_Ico _ E,←sum_range_add_sum_Ico _ E]
    have J:(∑i∈range K,boosted c K δ i)=∑i∈range K,|c i|:=by
      apply sum_congr rfl;intro i I
      simp [boosted,absCoeff,mem_range.mp I]
    have F:(∑i∈Ico K L,boosted c K δ i)=(∑i∈Ico K L,|c i|)+(∑i∈Ico K L,|c i|)/δ:=by
      rw [sum_div,←sum_add_distrib]
      apply sum_congr rfl;intro i I
      simp [boosted,absCoeff,not_lt_of_ge (mem_Ico.mp I).1,div_eq_mul_inv]
      ring
    rw [J,F];ring
  rw [A]
  have J:(∑i∈range L,|c i|) ≤ total c:=H.sum_le_tsum _ (fun _ _=>abs_nonneg _)
  have T:(∑i∈Ico K L,|c i|)/δ ≤ δ:=by
    apply (div_le_iff₀ D).2
    rw [←sq]
    exact (tail_mass_bound c H E).trans R
  linarith

theorem boosted_summable(c:ℕ→ℝ)(H:Summable (fun i=>|c i|))(K:ℕ){δ:ℝ}(D:0<δ):
    Summable (fun i=>|boosted c K δ i|):=by
  have M(i:ℕ):|boosted c K δ i| ≤ (1+δ⁻¹)*|c i|:=by
    rw [abs_of_nonneg (boosted_nonneg c K D i)]
    unfold boosted absCoeff
    split_ifs with E
    · rw [mul_one]
      have G:1 ≤ 1+δ⁻¹:=by linarith [inv_nonneg.mpr D.le]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right G (abs_nonneg (c i))
    · rw [mul_comm]
  exact Summable.of_nonneg_of_le (fun _=>abs_nonneg _) M (H.mul_left _)

#print axioms boosted_bound
#print axioms boosted_sum
end
end AdS5CFT4.Localization.IndexHaarStable

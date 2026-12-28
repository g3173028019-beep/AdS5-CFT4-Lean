import AdS5CFT4.Perturbative.BFKLNLOZeroSeries
/-! # Actual tails of the NLO zero-spin double series.
Telescoping positive rational majorants control both cutoffs and
the full absolute inner/outer double sum. This also gives a small
rigorous numerical interval without trusting a floating point sum. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.NLO
open Real Filter Finset
open scoped Topology

theorem telescoping {f : ℕ→ℝ} (F : Tendsto f atTop (𝓝 0)) (D : ∀n,f (n+1)≤f n) :
    HasSum (fun n=>f n-f (n+1)) (f 0) := by
  have E (n:ℕ) : ∑ i∈range n,(f i-f (i+1))=f 0-f n := by
    induction n with
    | zero=>simp
    | succ n ih=>rw [sum_range_succ,ih];ring
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n=>sub_nonneg.mpr (D n)) _).mpr
  simp_rw [E]
  simpa using tendsto_const_nhds.sub F

def invLevel (K n : ℕ) : ℝ := 1/((K:ℝ)+n)
theorem level_lim (K : ℕ) : Tendsto (invLevel K) atTop (𝓝 0) := by
  have D : Tendsto (fun n:ℕ=>(K:ℝ)+(n:ℝ)) atTop atTop := by
    simpa [add_comm] using tendsto_atTop_add_const_right atTop (K:ℝ) tendsto_natCast_atTop_atTop
  unfold invLevel
  simpa [one_div,Function.comp_def] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp D

theorem level_decrease {K : ℕ} (H : 0<K) (n : ℕ) : invLevel K (n+1)≤ invLevel K n := by
  unfold invLevel;push_cast
  apply one_div_le_one_div_of_le (by positivity)
  linarith

theorem abs_inner_bound (k : ℕ) : (∑'r,a k r)≤2/((k:ℝ)+1) := by
  have Q:=telescoping (level_lim (k+1)) (level_decrease (by omega : 0<k+1))
  have U (r:ℕ) : a k r≤2*(invLevel (k+1) r-invLevel (k+1) (r+1)) := by
    unfold a invLevel;push_cast
    have P:0<(k:ℝ)+(r:ℝ)+1:=by positivity
    have R:0<(k:ℝ)+(r:ℝ)+2:=by positivity
    field_simp [P.ne',R.ne'] <;>nlinarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) r]
  have T:=(a_summable k).tsum_le_tsum U (Q.mul_left 2).summable
  rw [(Q.mul_left 2).tsum_eq] at T
  simpa [invLevel,Nat.cast_add,div_eq_mul_inv] using T

theorem abs_outer_bound : Summable (fun k=> (∑'r,a k r)/((k:ℝ)+1/2)) := by
  apply Summable.of_nonneg_of_le _ _ ((zsum (by norm_num : 1<2)).mul_left 4)
  · intro k;apply div_nonneg (tsum_nonneg fun r=>(a_pos k r).le);positivity
  · intro k
    apply (div_le_div_of_nonneg_right (abs_inner_bound k) (by positivity)).trans
    unfold zTerm
    have P:0<(k:ℝ)+1:=by positivity
    have Q:0<(k:ℝ)+1/2:=by positivity
    field_simp [P.ne',Q.ne']
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]

theorem b_finite (k R : ℕ) :
    b k=(∑ r∈range R,pair k r)+b (k+2*R) := by
  rw [β_pair k,β_pair (k+2*R),←(pair_summable k).sum_add_tsum_nat_add R]
  congr 1
  apply tsum_congr
  intro r;unfold pair a;push_cast;ring

theorem b_finite_bounds (k R : ℕ) :
    (∑ r∈range R,pair k r)≤b k ∧
    b k≤(∑ r∈range R,pair k r)+a (k+2*R) 0 := by
  rw [b_finite k R]
  constructor <;>linarith [b_pos (k+2*R),b_le (k+2*R)]

theorem outer_tail {K : ℕ} (H : 0<K) :
    (∑'n,pTerm (n+K))≤1/(K:ℝ)^2 := by
  have L : Tendsto (fun n=>invLevel K n^2) atTop (𝓝 0) := by simpa using (level_lim K).pow 2
  have Q:=telescoping L (fun n=>pow_le_pow_left₀ (by unfold invLevel;positivity) (level_decrease H n) 2)
  have U (n:ℕ) : pTerm (n+K)≤ invLevel K n^2-invLevel K (n+1)^2 := by
    apply (p_upper (n+K)).trans
    unfold invLevel zTerm
    push_cast
    have P:0<(K:ℝ)+(n:ℝ):=by positivity
    have R:0<(K:ℝ)+(n:ℝ)+1:=by positivity
    field_simp [P.ne',R.ne']
    nlinarith [Nat.cast_nonneg (α:=ℝ) n,show 0≤(K:ℝ) by positivity]
  have S:=p_summable.comp_injective (i:=fun n:ℕ=>n+K) (fun a b e=>by dsimp at e;omega)
  have T:=S.tsum_le_tsum U Q.summable
  rw [Q.tsum_eq] at T
  simpa [invLevel,one_div,inv_pow] using T

def lower (K R : ℕ) : ℝ :=
  ∑ k∈range K, (∑ r∈range R,pair k r)/((k:ℝ)+1/2)
def upper (K R : ℕ) : ℝ :=
  ∑ k∈range K, ((∑ r∈range R,pair k r)+a (k+2*R) 0)/((k:ℝ)+1/2)

theorem actual_cutoff_bounds {K : ℕ} (H : 0<K) (R : ℕ) :
    lower K R≤P ∧ P≤upper K R+1/(K:ℝ)^2 := by
  have E:=p_summable.sum_add_tsum_nat_add K
  have B0:lower K R≤∑ k∈range K,pTerm k := by
    unfold lower pTerm
    apply sum_le_sum
    intro k _
    exact div_le_div_of_nonneg_right (b_finite_bounds k R).1 (by positivity)
  have B1:(∑ k∈range K,pTerm k)≤upper K R := by
    unfold upper pTerm
    apply sum_le_sum
    intro k _
    exact div_le_div_of_nonneg_right (b_finite_bounds k R).2 (by positivity)
  have Z:0≤∑'n,pTerm (n+K):=tsum_nonneg fun n=>p_nonneg _
  have T:=outer_tail H
  unfold P
  rw [←E]
  constructor <;>linarith

end AdS5CFT4.Perturbative.Regge.NLO
#print axioms AdS5CFT4.Perturbative.Regge.NLO.abs_outer_bound
#print axioms AdS5CFT4.Perturbative.Regge.NLO.actual_cutoff_bounds

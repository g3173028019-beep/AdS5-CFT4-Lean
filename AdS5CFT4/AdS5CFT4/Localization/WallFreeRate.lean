import Mathlib
/-! # The large-N rate of the zero-source T[SU(N)] product
No Stirling expansion or Barnes-function asymptotic is required:
the k-th term of exp(N) gives k log N−N ≤ log(k!) uniformly for
0≤ k<N. This is enough to separate the (N²/2)log N term. -/
open Real Finset Filter Tendsto
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.WallFreeRate
def G (n:ℕ):=∏k∈range n,(k.factorial:ℝ)
def h (n:ℕ):ℝ:=(n:ℝ)*((n:ℝ)-1)/2
def value (n:ℕ):=((2*π)^(n.choose 2)*G n)⁻¹
theorem degree (n:ℕ):((n.choose 2:ℕ):ℝ)=h n:=by
  induction n with
  |zero=>simp [h]
  |succ n ih=>rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,ih];unfold h;push_cast;ring
theorem Gpos (n:ℕ):0< G n:=Finset.prod_pos fun i _ ↦by exact_mod_cast Nat.factorial_pos i
theorem free (n:ℕ): -log (value n)=h n*log (2*π)+∑k∈range n,log (k.factorial:ℝ):=by
  unfold value;rw [log_inv,neg_neg,log_mul (by positivity) (Gpos n).ne',log_pow,degree]
  unfold G;rw [log_prod (fun i _ ↦by exact_mod_cast Nat.factorial_ne_zero i)]
theorem flat (n:ℕ):((∑k∈range n,(k:ℝ)):ℝ)=h n:=by
  induction n with
  |zero=>simp [h]
  |succ n ih=>rw [sum_range_succ,ih];unfold h;push_cast;ring
theorem envelope {n:ℕ}(N:0< n):
    h n*log n-(n:ℝ)^2 ≤ ∑k∈range n,log (k.factorial:ℝ) ∧
      (∑k∈range n,log (k.factorial:ℝ))≤ h n*log n:=by
  have P:0<(n:ℝ):=by exact_mod_cast N
  have A(k:ℕ):k*log n-n≤ log (k.factorial:ℝ):=by
    have X:=log_le_log (div_pos (pow_pos P k) (by exact_mod_cast k.factorial_pos)) (pow_div_factorial_le_exp n P.le k)
    rw [log_exp,log_div (pow_ne_zero _ P.ne') (by exact_mod_cast k.factorial_ne_zero),log_pow] at X;linarith
  have B(k:ℕ)(K:k∈range n):log (k.factorial:ℝ)≤ k*log n:=by
    rw [←log_pow];apply log_le_log (by exact_mod_cast k.factorial_pos)
    exact_mod_cast k.factorial_le_pow.trans (Nat.pow_le_pow_left (mem_range.mp K).le _)
  have X:=Finset.sum_le_sum (s:=range n) (fun k _ ↦A k)
  have Y:=Finset.sum_le_sum (s:=range n) (fun k H ↦B k H)
  simp only [sum_sub_distrib,←sum_mul,flat,sum_const,card_range,nsmul_eq_mul] at X Y
  exact ⟨by nlinarith only [X],Y⟩
theorem rate:Tendsto (fun n:ℕ ↦ -log (value n)/((n:ℝ)^2*log n)) atTop (𝓝 (1/2)):=by
  have I:Tendsto (fun n:ℕ ↦(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have J:Tendsto (fun n:ℕ ↦(log (n:ℝ))⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have C:Tendsto (fun n:ℕ ↦(1-(n:ℝ)⁻¹)/2) atTop (𝓝 (1/2)):=by simpa using (tendsto_const_nhds (x:=1)|>.sub I).div_const 2
  have U:=C.mul ((J.const_mul (log (2*π))).const_add 1)
  simp at U
  have V:=U.sub J;simp at V
  rw [show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' V U
  all_goals
    filter_upwards [eventually_ge_atTop 2] with n N
    have P:1<(n:ℝ):=by exact_mod_cast (show 1< n by omega)
    have L:=log_pos P
    have P0:0<(n:ℝ):=by linarith
    have X:=envelope (show 0< n by omega)
    rw [free];unfold h at *
    field_simp [L.ne',P0.ne']
    first | nlinarith only [X.1] | nlinarith only [X.2]
#print axioms rate
end AdS5CFT4.Localization.WallFreeRate

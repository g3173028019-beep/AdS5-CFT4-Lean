import AdS5CFT4.Localization.SymmetricCenter
import AdS5CFT4.Localization.WindingEntropy
/-! # Dilute-rank entropy of the actual symmetric trace
The exact finite-rank center projection is now in SymmetricCenter. -/
open Real Set Filter MeasureTheory Finset
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.SymmetricCharacter
open CanonicalObservable HighWinding

theorem entropy_vanishes (k : ℕ → ℕ)
    (fill0 : Tendsto (fun N ↦ filling N (k N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ log (dim N (k N):ℝ)/N) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds];intro ε he
  let d := ε/2
  have hd : 0<d := by unfold d;positivity
  have logd : log (1+d)<ε := by linarith [log_le_sub_one_of_pos (by positivity : 0<1+d),show d=ε/2 from rfl]
  have U := (((tendsto_const_nhds (x:=(1:ℝ))).add fill0).mul_const (log (1+d))).sub (fill0.mul_const (log d))
  simp only [add_zero,one_mul,zero_mul,sub_zero] at U
  filter_upwards [eventually_ge_atTop 1,U.eventually (gt_mem_nhds logd)] with N hn h
  have n : (0:ℝ)<N := by exact_mod_cast hn
  have dp : (0:ℝ)<dim N (k N) := by exact_mod_cast dim_pos hn _
  have L : 0≤log (dim N (k N):ℝ)/N := div_nonneg (log_nonneg (by exact_mod_cast dim_pos hn (k N))) n.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg L]
  change (1+filling N (k N))*log (1+d)-filling N (k N)*log d<ε at h
  have ub := binomial_cap (N:=N+k N) (j:=k N) (by omega) hd.le
  have cmp : (dim N (k N):ℝ)≤(N+k N).choose (k N) := by
    rw [dimension];exact_mod_cast Nat.choose_le_choose (k N) (show N+k N-1≤N+k N by omega)
  have logcap := log_le_log (mul_pos dp (pow_pos hd (k N))) ((mul_le_mul_of_nonneg_right cmp (pow_pos hd _).le).trans ub)
  rw [log_mul dp.ne' (pow_pos hd _).ne',log_pow,log_pow,Nat.cast_add] at logcap
  apply lt_of_le_of_lt _ h
  apply (div_le_iff₀ n).mpr
  unfold filling;field_simp [n.ne'] at *
  nlinarith only [logcap]
#print axioms entropy_vanishes
end AdS5CFT4.Localization.SymmetricCharacter

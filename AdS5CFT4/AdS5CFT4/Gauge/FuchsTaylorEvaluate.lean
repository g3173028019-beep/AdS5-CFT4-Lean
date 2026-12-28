import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.SpecificLimits.Normed
/-! Actual evaluation of norm-majorized vector Taylor series,
their ordinary derivatives, and their positive analytic radius.
All estimates concern the infinite sequence, not finite jets. -/
noncomputable section
namespace AdS5CFT4.Gauge.FuchsTaylor
open Real Finset Filter Set
open scoped BigOperators Topology NNReal ENNReal
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
def seriesEval(c:ℕ→E)(t:ℝ):E:=∑'n:ℕ,t^n • c n
def seriesD(c:ℕ→E)(n:ℕ):E:=((n+1:ℕ):ℝ) • c (n+1)
theorem series_summable_norm{c:ℕ→E}{D S:ℝ}(dp:0<D)(sp:0<S)(B:∀n,‖c n‖≤D*S^n){t:ℝ}(ht:S*‖t‖<1):
    Summable (fun n:ℕ=>‖t^n • c n‖):=by
  have G:Summable (fun n:ℕ=>D*(S*‖t‖)^n):=(summable_geometric_of_lt_one (mul_nonneg sp.le (norm_nonneg _)) ht).mul_left D
  apply Summable.of_nonneg_of_le (fun n=>norm_nonneg _) _ G
  intro n
  rw [norm_smul,norm_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_left (B n) (pow_nonneg (norm_nonneg _) n)).trans_eq (by ring)
theorem series_summable{c:ℕ→E}{D S:ℝ}(dp:0<D)(sp:0<S)(B:∀n,‖c n‖≤D*S^n){t:ℝ}(ht:S*‖t‖<1):
    Summable (fun n:ℕ=>t^n • c n):=(series_summable_norm dp sp B ht).of_norm
theorem series_eval_zero(c:ℕ→E):seriesEval c 0=c 0:=by
  unfold seriesEval
  rw [tsum_eq_single 0]
  · simp
  · intro b hb;rw [zero_pow hb,zero_smul]
theorem succ_bound(n:ℕ):((n+1:ℕ):ℝ)≤2^n:=by
  induction n with
  | zero=>norm_num
  | succ n IH=>push_cast at IH ⊢;rw [pow_succ];nlinarith
theorem seriesD_bound{c:ℕ→E}{D S:ℝ}(dp:0<D)(sp:0<S)(B:∀n,‖c n‖≤D*S^n):
    ∀n,‖seriesD c n‖≤D*S*(2*S)^n:=by
  intro n
  unfold seriesD
  rw [norm_smul,Real.norm_natCast]
  have H:=mul_le_mul (succ_bound n) (B (n+1)) (norm_nonneg _) (by positivity)
  rw [pow_succ] at H
  exact H.trans_eq (by rw [mul_pow];ring)
theorem series_tail{c:ℕ→E}{D S:ℝ}(dp:0<D)(sp:0<S)(B:∀n,‖c n‖≤D*S^n){t:ℝ}(ht:S*‖t‖<1):
    seriesEval c t=c 0+∑'n:ℕ,t^(n+1) • c (n+1):=by
  unfold seriesEval
  rw [(series_summable dp sp B ht).tsum_eq_zero_add,pow_zero,one_smul]
theorem actual_series_deriv{c:ℕ→E}{D S:ℝ}(dp:0<D)(sp:0<S)(B:∀n,‖c n‖≤D*S^n)
    {t:ℝ}(ht:‖t‖<1/(4*S)):
    HasDerivAt (seriesEval c) (seriesEval (seriesD c) t) t:=by
  let r:ℝ:=1/(4*S)
  have rp:0<r:=by unfold r;positivity
  let f:ℕ→ℝ→E:=fun n z=>z^(n+1) • c (n+1)
  let g:ℕ→ℝ→E:=fun n z=>z^n • seriesD c n
  let m:ℕ→ℝ:=fun n=>D*S*(2*S*r)^n
  have M:2*S*r=1/2:=by unfold r;field_simp [sp.ne'] <;>ring
  have S1:Summable m:=by unfold m;rw [M];exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have DF(n:ℕ)(z:ℝ):HasDerivAt (f n) (g n z) z:=by
    unfold f g seriesD
    convert (hasDerivAt_pow (n+1) z).smul_const (c (n+1)) using 1
    all_goals simp [smul_smul,mul_comm]
  have BG(n:ℕ)(z:ℝ)(hz:z∈Metric.ball 0 r):‖g n z‖≤m n:=by
    have H:‖z‖≤r:=le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hz)
    unfold g m;rw [norm_smul,norm_pow,mul_pow (2*S) r]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) H n) (seriesD_bound dp sp B n) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have Z:Summable (fun n=>f n 0):=by
    have V(n:ℕ):f n 0=0:=by unfold f;rw [zero_pow (by omega),zero_smul]
    simp_rw [V];exact summable_zero
  have U:HasDerivAt (fun z=>∑'n,f n z) (∑'n,g n t) t:=
    hasDerivAt_tsum_of_isPreconnected S1 Metric.isOpen_ball ((convex_ball (0:ℝ) r).isPreconnected)
      (fun n z _=>DF n z) BG (Metric.mem_ball_self rp) Z (by simpa only [Metric.mem_ball,dist_zero_right] using ht)
  have E:HasDerivAt (fun z=>c 0+∑'n,f n z) (seriesEval (seriesD c) t) t:=U.const_add (c 0)
  apply E.congr_of_eventuallyEq
  filter_upwards [Metric.isOpen_ball.mem_nhds (show t∈Metric.ball (0:ℝ) r by simpa only [Metric.mem_ball,dist_zero_right] using ht)] with z hz
  have H:‖z‖<r:=by simpa only [Metric.mem_ball,dist_zero_right] using hz
  have V:S*r=1/4:=by unfold r;field_simp [sp.ne']
  exact series_tail dp sp B (by nlinarith [mul_lt_mul_of_pos_left H sp])
def vectorSeries(c:ℕ→E):FormalMultilinearSeries ℝ ℝ E:=
  fun n=>ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)
theorem actual_series_analytic{c:ℕ→E}{D S:ℝ}(dp:0<D)(sp:0<S)(B:∀n,‖c n‖≤D*S^n):
    AnalyticAt ℝ (seriesEval c) 0:=by
  let r:ℝ≥0:=⟨1/(2*S),by positivity⟩
  have rp:0<(r:ℝ):=by change 0<1/(2*S);positivity
  let p:=vectorSeries c
  have R:(r:ℝ≥0∞)≤p.radius:=by
    apply p.le_radius_of_bound D
    intro n
    have H:‖p n‖=‖c n‖:=by simp [p,vectorSeries]
    rw [H]
    have T:S*(r:ℝ)=1/2:=by change S*(1/(2*S))=1/2;field_simp [sp.ne'] <;>ring
    calc
      _ ≤ D*S^n*(r:ℝ)^n:=mul_le_mul_of_nonneg_right (B n) (pow_nonneg rp.le _)
      _ = D*(1/2:ℝ)^n:=by rw [←T,mul_pow];ring
      _ ≤ D:=mul_le_of_le_one_right dp.le (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨p,(r:ℝ≥0∞),R,by exact_mod_cast rp,?_⟩
  intro t ht
  have T:‖t‖<(r:ℝ):=by
    rw [Metric.mem_eball,edist_dist,dist_zero_right] at ht
    rwa [←ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_lt_ofReal_iff rp] at ht
  have S0:S*(r:ℝ)=1/2:=by change S*(1/(2*S))=1/2;field_simp [sp.ne'] <;>ring
  have S1:S*‖t‖<1:=by nlinarith [mul_lt_mul_of_pos_left T sp]
  have EQ(n:ℕ):p n (fun _=>t)=t^n • c n:=by simp [p,vectorSeries,ContinuousMultilinearMap.mkPiRing_apply]
  simpa [seriesEval,EQ] using (series_summable dp sp B S1).hasSum
#print axioms actual_series_deriv
#print axioms actual_series_analytic
end AdS5CFT4.Gauge.FuchsTaylor

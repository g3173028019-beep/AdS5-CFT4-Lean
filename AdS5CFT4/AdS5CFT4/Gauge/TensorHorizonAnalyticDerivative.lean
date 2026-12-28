import AdS5CFT4.Gauge.TensorHorizonRadius
import Mathlib.Analysis.Calculus.SmoothSeries
/-! Actual convergent series and its complex derivatives on a
strictly smaller disk. The estimates use all original coefficients,
not only a finite polynomial truncation. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Complex PowerSeries Set Filter
open scoped PowerSeries Topology
def seriesValue (Y:ℂ⟦X⟧) (z:ℂ):ℂ:=∑'m:ℕ,coeff m Y*z^m
def CoeffBound (Y:ℂ⟦X⟧) (D S:ℝ):Prop:=∀m:ℕ,‖coeff m Y‖≤D*S^m
theorem value_summable {Y:ℂ⟦X⟧} {D S:ℝ} (p:0<D) (s:1≤S) (B:CoeffBound Y D S) {z:ℂ}
    (hz:S*‖z‖<1):Summable (fun m:ℕ=>coeff m Y*z^m):=by
  have sp:0≤S:=by linarith
  have G:Summable (fun m:ℕ=>(S*‖z‖)^m):=summable_geometric_of_lt_one (mul_nonneg sp (norm_nonneg _)) hz
  apply Summable.of_norm_bounded (G.mul_left D)
  intro m;rw [norm_mul,norm_pow,mul_pow]
  exact (mul_le_mul_of_nonneg_right (B m) (pow_nonneg (norm_nonneg z) m)).trans_eq (by ring)
theorem succ_le_two_pow_real (m:ℕ):((m:ℝ)+1)≤2^m:=by
  induction m with
  | zero=>norm_num
  | succ m IH=>
    rw [Nat.cast_succ,pow_succ]
    nlinarith [show (0:ℝ)≤m by positivity]
theorem derivative_bound {Y:ℂ⟦X⟧} {D S:ℝ} (p:0<D) (s:1≤S) (B:CoeffBound Y D S):
    CoeffBound (derivative Y) (D*S) (2*S):=by
  intro m;rw [coeff_derivative,norm_mul,show ‖(m:ℂ)+1‖=(m:ℝ)+1 by simpa only [Nat.cast_succ] using (Complex.norm_natCast (m+1))]
  have M:=mul_le_mul (B (m+1)) (succ_le_two_pow_real m) (by positivity) (by positivity)
  rw [pow_succ] at M
  exact M.trans_eq (by rw [mul_pow];ring)
theorem eval_tail {Y:ℂ⟦X⟧} {D S:ℝ} (p:0<D) (s:1≤S) (B:CoeffBound Y D S) {z:ℂ}
    (hz:S*‖z‖<1):
    seriesValue Y z=coeff 0 Y+∑'m:ℕ,coeff (m+1) Y*z^(m+1):=by
  unfold seriesValue
  rw [(value_summable p s B hz).tsum_eq_zero_add,pow_zero,mul_one]
theorem series_hasDeriv {Y:ℂ⟦X⟧} {D S:ℝ} (p:0<D) (s:1≤S) (B:CoeffBound Y D S)
    {z:ℂ} (hz:‖z‖<1/(4*S)):
    HasDerivAt (seriesValue Y) (seriesValue (derivative Y) z) z:=by
  let r:ℝ:=1/(4*S)
  have S1:0<S:=by linarith
  have r1:0<r:=by unfold r;positivity
  let f:ℕ→ℂ→ℂ:=fun m u=>coeff (m+1) Y*u^(m+1)
  let g:ℕ→ℂ→ℂ:=fun m u=>coeff m (derivative Y)*u^m
  let a:ℕ→ℝ:=fun m=>D*S*(2*S*r)^m
  have W:2*S*r=1/2:=by unfold r;field_simp [S1.ne'];ring
  have H:Summable a:=by
    unfold a;rw [W];exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (D*S)
  have Df (m:ℕ) (u:ℂ):HasDerivAt (f m) (g m u) u:=by
    unfold f g;rw [coeff_derivative]
    convert (hasDerivAt_pow (m+1) u).const_mul (coeff (m+1) Y) using 1 <;>simp only [Nat.add_sub_cancel] <;>push_cast <;>ring
  have G (m:ℕ) (u:ℂ) (hu:u∈Metric.ball (0:ℂ) r):‖g m u‖≤a m:=by
    have ur:‖u‖≤r:=le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hu)
    unfold g a;rw [norm_mul,norm_pow,mul_pow (2*S) r]
    exact (mul_le_mul (derivative_bound p s B m) (pow_le_pow_left₀ (norm_nonneg _) ur m) (by positivity) (by positivity)).trans_eq (by ring)
  have h0:Summable (fun m=>f m 0):=by
    have E:∀m,f m 0=0:=by intro m;unfold f;rw [zero_pow (by omega),mul_zero]
    simp_rw [E];exact summable_zero
  have A:HasDerivAt (fun u=>∑'m,f m u) (∑'m,g m z) z:=
    hasDerivAt_tsum_of_isPreconnected H Metric.isOpen_ball
      ((convex_ball (0:ℂ) r).isPreconnected) (fun m u _=>Df m u) G
      (Metric.mem_ball_self r1) h0 (by simpa only [Metric.mem_ball,dist_zero_right] using hz)
  have E:HasDerivAt (fun u=>coeff 0 Y+∑'m,f m u) (seriesValue (derivative Y) z) z:=by
    exact A.const_add (coeff 0 Y)
  apply E.congr_of_eventuallyEq
  filter_upwards [Metric.isOpen_ball.mem_nhds (show z∈Metric.ball (0:ℂ) r by simpa only [Metric.mem_ball,dist_zero_right] using hz)] with u hu
  have uR:‖u‖<r:=by simpa only [Metric.mem_ball,dist_zero_right] using hu
  have ur:S*‖u‖<1:=by
    have V:=mul_lt_mul_of_pos_left uR S1
    have t:S*r=1/4:=by unfold r;field_simp [S1.ne']
    linarith
  exact eval_tail p s B ur
theorem actual_series_two_derivatives {Y:ℂ⟦X⟧} {D S:ℝ} (p:0<D) (s:1≤S) (B:CoeffBound Y D S)
    {z:ℂ} (hz:‖z‖<1/(8*S)):
    HasDerivAt (seriesValue Y) (seriesValue (derivative Y) z) z ∧
      HasDerivAt (seriesValue (derivative Y)) (seriesValue (derivative (derivative Y)) z) z:=by
  have pS:0<S:=by linarith
  have A:1/(8*S)≤1/(4*S):=by apply one_div_le_one_div_of_le (by positivity);nlinarith
  exact ⟨series_hasDeriv p s B (hz.trans_le A),
    series_hasDeriv (D:=D*S) (S:=2*S) (by positivity) (by linarith) (derivative_bound p s B)
      (by convert hz using 1 <;>ring)⟩
#print axioms series_hasDeriv
#print axioms actual_series_two_derivatives
end AdS5CFT4.Gauge.TensorMomentum.Frobenius


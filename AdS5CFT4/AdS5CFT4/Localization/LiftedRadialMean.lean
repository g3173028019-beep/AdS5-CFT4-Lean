import AdS5CFT4.Localization.LiftedInverseRadius
/-! # No replacement of an unbounded inverse-radius insertion by its saddle value
For X=ρr/√N use 3/2−X²/2 ≤ X⁻¹ ≤ (1+X⁻²)/2 at positive X, with
the two original measured moments. This gives an O(1/N) correction and
a true, uncut-integral convergence statement. -/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LiftedRadialMean
open InstantonChiRadial InstantonShell LiftedInverseRadius
def finite (n:ℕ) (ρ:ℝ) (G:ℝ→ℝ):=IntegrableOn (fun r ↦G r*w n ρ r) (Ioi 0)
private theorem W (n:ℕ) {ρ r:ℝ} (R:0<r):0<w n ρ r:=by unfold w;positivity
private theorem mass {ρ:ℝ} (h:0<ρ) (n:ℕ):IntegrableOn (w n ρ) (Ioi 0) := by
  simpa only [Nat.mul_zero,pow_zero,one_mul] using l1 h n 0
private theorem scaled_L {ρ:ℝ} (h:0<ρ) (n:ℕ):finite n ρ (fun r ↦scaled n ρ r^2) := by
  unfold finite;apply Integrable.of_integral_ne_zero;intro bad
  have H:=true_radius h n;unfold expect at H;rw [bad,zero_div] at H
  have K:1<2*N n:=by unfold N;have:=Nat.cast_nonneg (α:=ℝ) n;linarith
  exact (sub_pos.mpr ((div_lt_one (by unfold N;positivity)).mpr K)).ne H
private theorem inverse_L {ρ:ℝ} (h:0<ρ) (m:ℕ):finite (m+1) ρ (fun r ↦invR (m+1) ρ r^2) := by
  unfold finite;apply Integrable.of_integral_ne_zero;intro bad
  have H:=true_inverse h m;unfold expect at H;rw [bad,zero_div] at H
  exact (by unfold N;positivity:0<N (m+1)/((m:ℝ)+2)).ne H
private theorem affine {ρ:ℝ} (h:0<ρ) (n:ℕ) (G:ℝ→ℝ) (L:finite n ρ G) (a b:ℝ):
    finite n ρ (fun r ↦a+b*G r) ∧expect n ρ (fun r ↦a+b*G r)=a+b*expect n ρ G := by
  have e (r): (a+b*G r)*w n ρ r=a*w n ρ r+b*(G r*w n ρ r):=by ring
  have M:=mass h n
  have K:IntegrableOn (fun r ↦b*(G r*w n ρ r)) (Ioi 0):=L.const_mul b
  constructor
  · unfold finite;simp_rw [e];exact (M.const_mul a).add K
  · unfold expect;simp_rw [e];rw [integral_add (M.const_mul _) K,integral_const_mul,integral_const_mul]
    have U:(∫r in Ioi (0:ℝ),w n ρ r)=moment n 0 ρ:=by simp [moment]
    rw [U];field_simp [(pos h n 0).ne']
private theorem le_of {ρ:ℝ} (h:0<ρ) (n:ℕ) {G F:ℝ→ℝ} (L:finite n ρ G) (K:finite n ρ F)
    (P:∀r,0<r→G r≤F r):expect n ρ G≤expect n ρ F := by
  unfold expect;apply div_le_div_of_nonneg_right _ (pos h n 0).le
  apply integral_mono_ae L K;filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact mul_le_mul_of_nonneg_right (P r hr) (W n hr).le
theorem bounded {ρ:ℝ} (h:0<ρ) (m:ℕ):
    1≤expect (m+1) ρ (invR (m+1) ρ) ∧expect (m+1) ρ (invR (m+1) ρ)≤1+1/(2*((m:ℝ)+2)) := by
  let n:=m+1
  have U:=affine h n _ (inverse_L h m) (1/2) (1/2)
  have L:=affine h n _ (scaled_L h n) (3/2) (-1/2)
  have I:finite n ρ (invR n ρ):=by
    apply U.1.mono' (by unfold invR w;fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have P:(0:ℝ) ≤ invR n ρ r:=by unfold invR;exact div_nonneg (sqrt_nonneg _) (mul_nonneg h.le hr.out.le)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg P (W n hr).le)]
    apply mul_le_mul_of_nonneg_right _ (W n hr).le
    nlinarith only [sq_nonneg (invR n ρ r-1)]
  have B:=le_of h n I U.1 (fun r _ ↦by nlinarith only [sq_nonneg (invR n ρ r-1)])
  have A:=le_of h n L.1 I (by
    intro r hr
    have P:0<scaled n ρ r:=by unfold scaled N;positivity
    have e:invR n ρ r=1/scaled n ρ r:=by unfold invR scaled;rw [one_div,inv_div]
    rw [e];apply (le_div_iff₀ P).mpr
    nlinarith only [mul_nonneg (sq_nonneg (scaled n ρ r-1)) (add_nonneg P.le (by norm_num:0≤(2:ℝ)))])
  rw [L.2,true_radius h] at A;rw [U.2,true_inverse h m] at B
  constructor
  · have K:0<1/(2*N n):=by unfold N;positivity
    linarith
  · apply B.trans_eq;unfold N;push_cast;field_simp (disch:=positivity) <;>ring
theorem limit {ρ:ℝ} (h:0<ρ):Tendsto (fun m:ℕ ↦expect (m+1) ρ (invR (m+1) ρ)) atTop (𝓝 1) := by
  have N':Tendsto (fun m:ℕ ↦(m:ℝ)+2) atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add tendsto_const_nhds
  have E:Tendsto (fun m:ℕ ↦(1:ℝ)/(2*((m:ℝ)+2))) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (N'.const_mul_atTop (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using E.const_add 1) (fun m ↦(bounded h m).1) (fun m ↦(bounded h m).2)
#print axioms bounded
#print axioms limit
end AdS5CFT4.Localization.LiftedRadialMean



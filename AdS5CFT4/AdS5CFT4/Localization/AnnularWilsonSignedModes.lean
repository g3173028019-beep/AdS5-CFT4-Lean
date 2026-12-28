import AdS5CFT4.Localization.AnnularWilsonSignedTail
import AdS5CFT4.Localization.AnnularWilsonBessel
/-! The actual signed-source limit and its absolutely convergent angular
Bessel series. The uniform rank bound uses absolute sources, and the
infinite mode sum is controlled by the summable positive cylinder. -/
open Real Finset Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.Annular

def modeClip(D:ℕ)(u v:ℝ)(k:ℕ):ℝ:=
  if k<D then ((k:ℝ)+1)*modePartial D u (k+1:ℕ)*modePartial D v (k+1:ℕ) else 0

theorem mode_clip_bound(D:ℕ)(u v:ℝ)(k:ℕ):‖modeClip D u v k‖≤cylinderMode |u| |v| k:=by
  rw [Real.norm_eq_abs]
  unfold modeClip
  split
  · unfold cylinderMode
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(k:ℝ)+1)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (partial_angular_abs D u _) (by positivity))
      (partial_angular_abs D v _) (abs_nonneg _) (by have P:=angular_mode_nonnegative (abs_nonneg u) (k+1:ℕ);positivity)
  · rw [abs_zero]
    exact cylinder_mode_nonnegative (abs_nonneg u) (abs_nonneg v) k

theorem mode_clip_limit(u v:ℝ)(k:ℕ):
    Tendsto (fun D:ℕ↦modeClip D u v k) atTop (𝓝 (cylinderMode u v k)):=by
  have H:=((mode_partial_real u (k+1:ℕ)).const_mul ((k:ℝ)+1)).mul (mode_partial_real v (k+1:ℕ))
  apply H.congr'
  filter_upwards [eventually_ge_atTop (k+1)] with D hd
  simp [modeClip,show k<D by omega]

theorem clip_tsum(D:ℕ)(u v:ℝ):∑'k,modeClip D u v k=cylinderPartial D u v:=by
  rw [tsum_eq_sum (s:=range D) (fun k hk↦by simp [modeClip,show ¬k<D by simpa using hk])]
  unfold cylinderPartial
  apply sum_congr rfl;intro k hk
  simp [modeClip,modePartial,mem_range.mp hk]

theorem cylinder_partial_real(u v:ℝ):
    Tendsto (fun D:ℕ↦cylinderPartial D u v) atTop (𝓝 (∑'k,cylinderMode u v k)):=by
  have H:=tendsto_tsum_of_dominated_convergence (cylinder_mode_summable (abs_nonneg u) (abs_nonneg v))
    (mode_clip_limit u v) (Eventually.of_forall (fun D k↦mode_clip_bound D u v k))
  simpa only [clip_tsum] using H

theorem actual_signed_mode_series(u v:ℝ):
    Tendsto (fun n:ℕ↦wilsonConnected n u v) atTop (𝓝 (∑'k,cylinderMode u v k)):=by
  rw [Metric.tendsto_nhds]
  intro ε E
  have P:=Metric.tendsto_nhds.mp (cylinder_partial_real u v) (ε/3) (by positivity)
  have Q:=Metric.tendsto_nhds.mp (tail_tends |u| |v|) (ε/3) (by positivity)
  obtain ⟨K,PK,QK⟩:=(P.and Q).exists
  rw [Real.dist_eq] at PK QK
  have R:=Metric.tendsto_nhds.mp (partial_rank_limit K u v) (ε/3) (by positivity)
  filter_upwards [R] with n H
  rw [Real.dist_eq] at H ⊢
  have A:=uniform_signed_tail n K u v
  have B:=abs_lt.mp H
  have C:=abs_lt.mp PK
  have D:=abs_lt.mp QK
  have AA:=abs_le.mp A
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

def besselCylinder(u v:ℝ):ℝ:=∑'k:ℕ,((k:ℝ)+1)*besselI u (k+1)*besselI v (k+1)

theorem signed_bessel_summable(u v:ℝ):Summable (fun k:ℕ↦((k:ℝ)+1)*besselI u (k+1)*besselI v (k+1)):=by
  have S:=cylinder_mode_summable_real u v
  change Summable (fun k:ℕ↦((k:ℝ)+1)*angularMode u (k+1:ℕ)*angularMode v (k+1:ℕ)) at S
  simpa only [cylinderMode,angular_bessel] using S

theorem actual_signed_bessel_series(u v:ℝ):
    Tendsto (fun n:ℕ↦wilsonConnected n u v) atTop (𝓝 (besselCylinder u v)):=by
  simpa only [cylinderMode,besselCylinder,angular_bessel] using actual_signed_mode_series u v

#print axioms cylinder_partial_real
#print axioms actual_signed_bessel_series
end AdS5CFT4.Localization.Annular

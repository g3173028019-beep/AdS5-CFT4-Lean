import AdS5CFT4.Localization.StrongCoupling
/-! # Planar gauge latitude at fixed polar cosine c>0
The identification of the 1/4-BPS gauge latitude with the Gaussian loop
at effective coupling c²λ uses the supersymmetric localization dictionary.
This sharp limit uses only the measured semicircle near its upper edge. -/
open Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.LatitudeGauge
def W (u : ℝ) := besselRatio ((u/2)^2)
theorem prefactor {c : ℝ} (hc : 0<c) :
    Tendsto (fun u : ℝ ↦ exp ((1-c)*u)*W (c*u)/W u) atTop (𝓝 (1/(c*√c))) := by
  have h:=planar_strong_edge
  have L:=((h.comp (tendsto_id.const_mul_atTop hc)).div h (show √(2/π)≠0 by positivity)).div_const (c*√c)
  rw [div_self (show √(2/π)≠0 by positivity)] at L
  apply L.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  simp only [Pi.div_apply,Function.comp_apply,id_eq,W,Real.sqrt_mul hc.le]
  rw [show (1-c)*u=-(c*u)+u by ring,Real.exp_add]
  by_cases H : besselRatio ((u/2)^2)=0
  · simp [H]
  · simp only [Real.exp_neg];field_simp [H,hc.ne',hu.ne',(Real.sqrt_pos.mpr hc).ne',(Real.sqrt_pos.mpr hu).ne',Real.exp_ne_zero]
    <;> ring
theorem lambda {c : ℝ} (hc : 0<c) :
    Tendsto (fun l : ℝ ↦ exp ((1-c)*√l)*besselRatio ((c^2*l)/4)/besselRatio (l/4))
      atTop (𝓝 (1/(c*√c))) := by
  apply ((prefactor hc).comp Real.tendsto_sqrt_atTop).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  simp only [Function.comp_apply,W,div_pow,mul_pow,Real.sq_sqrt hl.le];ring_nf
#print axioms lambda
end AdS5CFT4.Localization.LatitudeGauge


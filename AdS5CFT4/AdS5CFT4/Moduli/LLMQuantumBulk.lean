import AdS5CFT4.Moduli.LLMQuantumEdge
import AdS5CFT4.Moduli.LLMDiskConvolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bulk emergence from the finite-N regular coherent-state sea in
radius units R²=2ℏN. All L¹ probes converge to their true black-disk
Lebesgue value, hence in particular the full LLM boundary-to-bulk
Poisson field at every strictly positive height. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real Metric Set Filter MeasureTheory
open scoped Topology
def soft(N:ℕ)(p:ℂ):ℝ:=seaProfile N (‖p‖^2*N)
theorem soft_cont(N:ℕ):Continuous (soft N):=by
  unfold soft seaProfile weight;fun_prop
theorem soft_range(N:ℕ)(p:ℂ):0≤soft N p ∧ soft N p≤1:=bounded_sea N (by positivity)
theorem soft_ae:∀ᵐ p:ℂ, Tendsto (fun N↦soft N p) atTop (𝓝 ((ball (0:ℂ) 1).indicator (fun _↦(1:ℝ)) p)):=by
  have ns:∀ᵐ p:ℂ,p∉sphere (0:ℂ) 1:=by
    rw [ae_iff];simpa only [not_not, setOf_mem_eq] using Measure.addHaar_sphere (volume:Measure ℂ) (0:ℂ) 1
  filter_upwards [ns,volume.ae_ne (0:ℂ)] with p hp hn
  have pos:0<‖p‖:=norm_pos_iff.mpr hn
  have ne:‖p‖≠1:=by simpa [Metric.mem_sphere,dist_zero_right] using hp
  have sqne:‖p‖^2≠1:=by intro e;apply ne;nlinarith [sq_nonneg (‖p‖-1)]
  have t:=sharp_disk_limit (sq_pos_of_pos pos) sqne
  by_cases l:‖p‖<1
  · rw [indicator_of_mem (show p∈ball (0:ℂ) 1 by simpa [Metric.mem_ball] using l)]
    simpa only [soft,if_pos (show ‖p‖^2<1 by nlinarith [mul_pos (sub_pos.mpr l) (by positivity:0<1+‖p‖)])] using t
  · rw [indicator_of_notMem (show p∉ball (0:ℂ) 1 by simpa [Metric.mem_ball] using l)]
    simpa only [soft,if_neg (show ¬‖p‖^2<1 by nlinarith [le_of_not_gt l,sq_nonneg (‖p‖-1)])] using t
theorem all_probes (f:ℂ→ℝ)(hf:Integrable f):
    Tendsto (fun N↦∫p:ℂ,f p*soft N p) atTop (𝓝 (∫p in ball (0:ℂ) 1,f p)):=by
  rw [←integral_indicator measurableSet_ball]
  apply tendsto_integral_of_dominated_convergence (F:=fun N p↦f p*soft N p) (fun p↦‖f p‖) (fun N↦hf.aestronglyMeasurable.mul (soft_cont N).aestronglyMeasurable) hf.norm
  · intro N;filter_upwards with p;rw [norm_mul,Real.norm_eq_abs (soft N p),abs_of_nonneg (soft_range N p).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (soft_range N p).2
  · filter_upwards [soft_ae] with p hp
    have h:=hp.const_mul (f p)
    by_cases c:p∈ball (0:ℂ) 1
    · simpa only [indicator_of_mem c,mul_one] using h
    · simpa only [indicator_of_notMem c,mul_zero] using h
def softBulk(N:ℕ)(w:ℂ)(y:ℝ):ℝ:=1/2-∫p:ℂ,K y (w-p)*soft N p
theorem finite_to_bulk (w:ℂ){y:ℝ}(hy:0<y):
    Tendsto (fun N↦softBulk N w y) atTop (𝓝 (zfield (ball 0 1) w y)) :=by
  unfold softBulk zfield;rw [filling_original measurableSet_ball]
  exact (all_probes (fun p↦K y (w-p)) ((K_int hy).comp_sub_left w)).const_sub (1/2)
theorem finite_to_disk {r y:ℝ}(hr:0≤r)(hy:0<y):
    Tendsto (fun N↦softBulk N (r:ℂ) y) atTop (𝓝 (diskZ 1 r y)):=by
  rw [←(disk_convolution (by norm_num:0≤(1:ℝ)) hr hy).1];exact finite_to_bulk _ hy
#print axioms all_probes
#print axioms finite_to_disk
end AdS5CFT4.Moduli.LLM

import AdS5CFT4.SUSY.BoxPrimitives
import AdS5CFT4.SUSY.DilogEulerGerm

/-! # Euler reflection of the global Euclidean graph primitive
The germ at one half extends on the entire connected two-cut plane.
No analytic-continuation formula for a physical correlator is assumed. -/
open Set Metric Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace AdS5CFT4.SUSY.BoxPoly

def ge (z:ℂ):=gl z+gl (1-z)+Complex.log z *Complex.log (1-z)

theorem center_in : (1/2:ℂ)∈plane := Or.inl (Or.inr (by constructor <;> norm_num [Set.mem_setOf_eq]))

theorem log_analytic {z:ℂ} (h:z∈plane) :
    DifferentiableAt ℂ (fun z:ℂ↦Complex.log (1-z)) z := by
  exact ((differentiableAt_id.const_sub 1).clog (plane_cases h).2.2.2)

theorem log_offset {z:ℂ} (h:z∈plane) : al z = -Complex.log (1-z) := by
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U:=plane)
    ((Complex.analyticOnNhd_iff_differentiableOn plane_open).mpr
      (fun w hw↦(al_diff (plane_cases hw).1).differentiableWithinAt))
    ((Complex.analyticOnNhd_iff_differentiableOn plane_open).mpr
      (fun w hw↦(log_analytic hw).neg.differentiableWithinAt)) plane_connected center_in _ h
  filter_upwards [Metric.ball_mem_nhds (1/2:ℂ) (by norm_num:0<(1/4:ℝ))] with w hw
  exact (in_disk (local_roots hw).1).2

theorem euler_global {z:ℂ} (h:z∈plane) : ge z=eu (1/2) := by
  have da:DifferentiableOn ℂ ge plane := by
    intro w hw
    have P:=plane_cases hw
    have c:DifferentiableAt ℂ (fun y:ℂ↦1-y) w:=differentiableAt_id.const_sub 1
    exact (((gl_diff P.1).add ((gl_diff P.2.1).comp w c)).add
      ((Complex.differentiableAt_log P.2.2.1).mul (log_analytic hw))).differentiableWithinAt
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U:=plane)
    ((Complex.analyticOnNhd_iff_differentiableOn plane_open).mpr da)
    (analyticOnNhd_const (v:=eu (1/2))) plane_connected center_in _ h
  filter_upwards [Metric.ball_mem_nhds (1/2:ℂ) (by norm_num:0<(1/4:ℝ))] with w hw
  obtain ⟨a,b,-,-⟩:=local_roots hw
  change ge w=eu (1/2)
  unfold ge
  rw [(in_disk a).1,(in_disk b).1]
  exact euler_germ w hw

theorem conjlogs {z:ℂ}(h:z.im≠0) :
    Complex.log z+Complex.log (conj z)=2*(Real.log ‖z‖:ℂ) := by
  rw [Complex.log_conj z (fun e↦h (Complex.arg_eq_pi_iff.mp e).2)]
  apply Complex.ext
  · simp only [Complex.add_re,Complex.conj_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.log_re];norm_num
    <;> ring
  · simp

theorem global_box_reflection {z:ℂ}(h:z.im≠0) :
    glob ‖z‖ z-glob ‖z‖ (conj z) = -(glob ‖1-z‖ (1-z)-glob ‖1-z‖ (conj (1-z))) := by
  have q:(conj z).im≠0 := by simpa using h
  have p:(1-z).im≠0 := by simpa using h
  have t:(conj (1-z)).im≠0:=by simpa using p
  have E:ge z=ge (conj z) := (euler_global (nonreal_plane h)).trans (euler_global (nonreal_plane q)).symm
  have C:conj (1-z)=1-conj z:=by simp
  have L:=conjlogs h;have W:=conjlogs p
  rw [offsets _ (Or.inl h),offsets _ (Or.inl q),offsets _ (Or.inl p),offsets _ (Or.inl t),
    log_offset (nonreal_plane h),log_offset (nonreal_plane q),log_offset (nonreal_plane p),
    log_offset (nonreal_plane t),C,sub_sub_cancel,sub_sub_cancel]
  unfold ge at E
  rw [C] at W
  linear_combination E + (Complex.log (1-z)-Complex.log (1-conj z))/2 * (-L) +
    (Complex.log z-Complex.log (conj z))/2 * (-W)

#print axioms global_box_reflection
end AdS5CFT4.SUSY.BoxPoly

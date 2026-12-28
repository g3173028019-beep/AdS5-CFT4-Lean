import AdS5CFT4.SUSY.BoxAnalyticChart
import Mathlib.Analysis.Complex.Convex

/-! # Global analytic primitives of the Euclidean parameter graph
The log and dilog primitives are two linear combinations of the same
convergent graph integrals with fixed real logarithmic offsets. -/
open Set MeasureTheory Real Filter Metric
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.BoxPoly
open Localization.BoxRadial

def r₁ := exp (-1)
def r₂ := exp (-2)
def gl (z:ℂ) := 2*glob r₁ z-glob r₂ z
def al (z:ℂ) := glob r₂ z-glob r₁ z

theorem gl_diff {z:ℂ}(h:clear z) : DifferentiableAt ℂ gl z :=
  ((global_diff r₁ h).const_mul 2).sub (global_diff r₂ h)
theorem al_diff {z:ℂ}(h:clear z) : DifferentiableAt ℂ al z :=
  (global_diff r₂ h).sub (global_diff r₁ h)

theorem offsets (r:ℝ){z:ℂ}(h:clear z) : glob r z=gl z-(log r:ℂ)*al z := by
  have A:Integrable (fun t↦2*kernel r₁ z t-kernel r₂ z t) μ:=((global_i r₁ h).const_mul 2).sub (global_i r₂ h)
  have B:Integrable (fun t↦(log r:ℂ)*(kernel r₂ z t-kernel r₁ z t)) μ:=((global_i r₂ h).sub (global_i r₁ h)).const_mul _
  unfold gl al glob
  rw [←integral_const_mul,←integral_sub ((global_i r₁ h).const_mul 2) (global_i r₂ h),
    ←integral_sub (global_i r₂ h) (global_i r₁ h),←integral_const_mul,
    ←integral_sub A B]
  apply integral_congr_ae
  filter_upwards with t
  unfold kernel r₁ r₂;rw [log_exp,log_exp];push_cast;ring

theorem in_disk {z:ℂ}(h:‖z‖<1) : gl z=Li₂ z ∧ al z = -Complex.log (1-z) := by
  have I₁:glob r₁ z=primitive r₁ z:=integral_kernel (exp_pos _) (exp_lt_one_iff.mpr (by norm_num)) h
  have I₂:glob r₂ z=primitive r₂ z:=integral_kernel (exp_pos _) (exp_lt_one_iff.mpr (by norm_num)) h
  unfold gl al;rw [I₁,I₂];unfold primitive r₁ r₂;rw [log_exp,log_exp];push_cast
  constructor <;> ring

def upper:Set ℂ:={z|0<z.im}
def lower:Set ℂ:={z|z.im<0}
def strip:Set ℂ:={z|0<z.re}∩{z|z.re<1}
/-- Plane cut along the real rays outside (0,1). -/
def plane:Set ℂ:=(upper∪strip)∪lower

theorem plane_open : IsOpen plane :=
  ((isOpen_lt continuous_const Complex.continuous_im).union
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))).union (isOpen_lt Complex.continuous_im continuous_const)

theorem plane_connected : IsPreconnected plane := by
  have p:IsPreconnected strip := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have L:IsPreconnected (upper∪strip):=IsPreconnected.union (⟨1/2,1⟩:ℂ) (by change (0:ℝ)<1;norm_num)
    (by constructor <;> norm_num [Set.mem_ofPred_eq])
    (convex_halfSpace_im_gt 0).isPreconnected p
  exact IsPreconnected.union (⟨1/2,-1⟩:ℂ) (Or.inr (by constructor <;> norm_num [Set.mem_ofPred_eq])) (by change (-1:ℝ)<0;norm_num) L (convex_halfSpace_im_lt 0).isPreconnected

theorem plane_cases {z:ℂ}(h:z∈plane) :
    clear z ∧ clear (1-z) ∧ z∈Complex.slitPlane ∧ 1-z∈Complex.slitPlane := by
  change (0<z.im ∨ (0<z.re ∧ z.re<1)) ∨ z.im<0 at h
  simp only [clear,Complex.mem_slitPlane_iff,Complex.sub_im,Complex.one_im,zero_sub,
    neg_ne_zero,Complex.sub_re,Complex.one_re]
  rcases h with (p|⟨l,u⟩)|n
  · exact ⟨Or.inl p.ne',Or.inl p.ne',Or.inr p.ne',Or.inr p.ne'⟩
  · exact ⟨Or.inr u,Or.inr (by linarith),Or.inl l,Or.inl (by linarith)⟩
  · exact ⟨Or.inl n.ne,Or.inl n.ne,Or.inr n.ne,Or.inr n.ne⟩

theorem nonreal_plane {z:ℂ}(h:z.im≠0):z∈plane := by
  rcases lt_or_gt_of_ne h with n|p
  · exact Or.inr n
  · exact Or.inl (Or.inl p)

#print axioms offsets
end AdS5CFT4.SUSY.BoxPoly

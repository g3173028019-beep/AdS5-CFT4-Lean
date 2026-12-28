import AdS5CFT4.SUSY.BoxAntisymmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Holomorphy of the actual Euclidean parameter primitive away from its cut
A compact bound on the segment of denominators survives on a neighborhood
of the external root; the true logarithmic parameter dominates both the
integrand and its root derivative. -/
open Set MeasureTheory Real Filter
open scoped Topology ComplexConjugate
noncomputable section
namespace AdS5CFT4.SUSY.BoxPoly
open Localization.BoxRadial

def clear (z:ℂ) : Prop := z.im≠0 ∨ z.re<1
def glob (r:ℝ)(z:ℂ) := ∫t,kernel r z t ∂μ
def line (r t:ℝ) := -log r-log t

theorem log_int (r:ℝ) : Integrable (line r) μ := by
  change Integrable (fun t↦-log r-log t) μ
  have H:Integrable (fun t↦w r 0 t) μ:=wi r 0
  simpa only [w,logF,powF,pow_zero,one_mul,mul_one,sub_eq_add_neg] using H

theorem segment_nz {z:ℂ}(h:clear z){t:ℝ}(ht:t∈Icc (0:ℝ) 1) : 1-z*t≠0 := by
  intro bad
  have A:=congrArg Complex.re bad;have B:=congrArg Complex.im bad
  simp [Complex.mul_re,Complex.mul_im] at A B
  rcases h with hi|hi
  · rcases B with q|q
    · exact hi q
    · subst t;simp at A
  · rcases ht.1.eq_or_lt with q|q
    · subst t;simp at A
    · nlinarith only [A,mul_lt_mul_of_pos_right hi q,ht.2]

theorem segment_margin {z:ℂ}(h:clear z) :
    ∃a:ℝ,0<a ∧ ∀y∈Metric.ball z (a/2),∀t∈Icc (0:ℝ) 1,a/2≤‖1-y*t‖ := by
  have C:Continuous (fun t:ℝ↦‖1-z*t‖) := by fun_prop
  obtain ⟨s,hs,H⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (zero_le_one:0≤(1:ℝ))) C.continuousOn
  let a:=‖1-z*s‖
  have P:0<a:=norm_pos_iff.mpr (segment_nz h hs)
  refine ⟨a,P,?_⟩
  intro y hy t ht
  have m:a≤‖1-z*t‖:=H ht
  have q:‖(y-z)*(t:ℂ)‖≤‖y-z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1];exact mul_le_of_le_one_right (norm_nonneg _) ht.2
  have T:=norm_add_le (1-y*(t:ℂ)) ((y-z)*(t:ℂ))
  rw [show 1-y*(t:ℂ)+(y-z)*t=1-z*t by ring] at T
  rw [Metric.mem_ball,dist_eq_norm] at hy;linarith only [m,q,T,hy]

theorem global_i (r:ℝ){z:ℂ}(h:clear z) : Integrable (kernel r z) μ := by
  obtain ⟨a,P,B⟩:=segment_margin h
  have I:=(log_int r).norm.const_mul (‖z‖/(a/2))
  apply I.mono' (by unfold kernel;fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with t ht
  have M:=B z (Metric.mem_ball_self (by positivity)) t ⟨ht.1.le,ht.2.le⟩
  change ‖kernel r z t‖≤‖z‖/(a/2)*‖line r t‖
  rw [kernel,norm_mul,norm_div,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) M) (norm_nonneg _)

theorem global_diff (r:ℝ){z:ℂ}(h:clear z) : DifferentiableAt ℂ (glob r) z := by
  obtain ⟨a,P,B⟩:=segment_margin h
  let f:=fun y:ℂ↦ kernel r y
  let f' :=fun (y:ℂ)(t:ℝ)↦((1-y*t)^2)⁻¹*(line r t:ℂ)
  have major:=((log_int r).norm.const_mul (((a/2)^2)⁻¹))
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=f') (μ:=μ)
    (Metric.ball_mem_nhds z (by positivity:0<a/2)) (Eventually.of_forall (fun _↦by unfold f kernel;fun_prop))
    (global_i r h) (by unfold f' line;fun_prop) _ major _).2.differentiableAt
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with t ht
    intro y hy;have M:=B y hy t ⟨ht.1.le,ht.2.le⟩
    change ‖((1-y*t)^2)⁻¹*(line r t:ℂ)‖≤((a/2)^2)⁻¹*‖line r t‖
    rw [norm_mul,norm_inv,norm_pow,Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) M 2)) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with t ht
    intro y hy;have M:=B y hy t ⟨ht.1.le,ht.2.le⟩
    have nz:1-y*t≠0:=norm_pos_iff.mp ((show 0<a/2 by positivity).trans_le M)
    have D:=((hasDerivAt_id' y).div (((hasDerivAt_id' y).mul_const (t:ℂ)).const_sub 1) nz).mul_const (line r t:ℂ)
    apply D.congr_deriv;unfold f';field_simp [nz] <;> ring

#print axioms global_diff
end AdS5CFT4.SUSY.BoxPoly

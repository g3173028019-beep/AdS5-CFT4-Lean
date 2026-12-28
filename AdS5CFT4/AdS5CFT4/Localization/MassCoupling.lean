import AdS5CFT4.Localization.MassLaplacianKernel
import AdS5CFT4.Localization.MassPerturbation
/-! # Two coupling derivatives under a genuine measured pair integral
Only its actual second moment is required, not an assumed analytic series. -/
open MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.MassCoupling
open MassKernel MassCurvature MassLaplacianKernel MassEnvelope

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω→ℝ)

def source (s : ℝ) := ∫ x,kernel (s*X x) ∂μ
def source1 (s : ℝ) := ∫ x,K1 (s*X x)*X x ∂μ
def source2 (s : ℝ) := ∫ x,K2 (s*X x)*(X x)^2 ∂μ
def sourceJ (s : ℝ) := ∫ x,J (s*X x) ∂μ

@[fun_prop] theorem contK : Continuous kernel := continuous_iff_continuousAt.mpr (fun x ↦(dK x).continuousAt)
@[fun_prop] theorem contK1 : Continuous K1 := continuous_iff_continuousAt.mpr (fun x ↦(dK1 x).continuousAt)
@[fun_prop] theorem measK2 : Measurable K2 := by
  rw [show K2 = deriv K1 from (funext (fun x ↦(dK1 x).deriv)).symm];exact measurable_deriv _
theorem bound_0 (s z : ℝ) : ‖kernel (s*z)‖ ≤ 6*s^2*moment 3*z^2 := by
  rw [norm_eq_abs,abs_of_nonneg (bounds _).1];exact (bounds _).2.1.trans_eq (by ring)
theorem bound_1 (s z : ℝ) : ‖K1 (s*z)*z‖ ≤ 12*|s| *moment 3*z^2 := by
  rw [norm_eq_abs,abs_mul]
  have H := mul_le_mul_of_nonneg_right (global (s*z)).1 (abs_nonneg z)
  rw [abs_mul] at H
  exact H.trans_eq (by rw [show 12*(|s| *|z|)*moment 3*|z|=12*|s| *moment 3*|z|^2 by ring,sq_abs])
theorem bound_2 (s z : ℝ) : ‖K2 (s*z)*z^2‖ ≤ 36*moment 3*z^2 := by
  rw [norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg z)];exact mul_le_mul_of_nonneg_right (global _).2 (sq_nonneg _)

variable (M : Measurable X) (I : Integrable (fun x ↦(X x)^2) μ)

include M I
theorem i0 (s : ℝ) : Integrable (fun x ↦kernel (s*X x)) μ :=
  (I.const_mul _).mono' (contK.measurable.comp (M.const_mul s)).aestronglyMeasurable (Eventually.of_forall (fun x ↦bound_0 s _))
theorem i1 (s : ℝ) : Integrable (fun x ↦K1 (s*X x)*X x) μ :=
  (I.const_mul _).mono' (((contK1.measurable.comp (M.const_mul s)).mul M).aestronglyMeasurable) (Eventually.of_forall (fun x ↦bound_1 s _))
theorem i2 (s : ℝ) : Integrable (fun x ↦K2 (s*X x)*(X x)^2) μ :=
  (I.const_mul _).mono' (((measK2.comp (M.const_mul s)).mul (M.pow_const _)).aestronglyMeasurable) (Eventually.of_forall (fun x ↦bound_2 s _))

theorem source_d (s : ℝ) : HasDerivAt (source μ X) (source1 μ X s) s := by
  have B z (hz : z∈Metric.ball s 1) : |z| ≤ |s|+1 := by
    have H := abs_sub_abs_le_abs_sub z s
    rw [Metric.mem_ball,Real.dist_eq] at hz;linarith
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall (fun z ↦(i0 μ X M I z).aestronglyMeasurable)) (i0 μ X M I s)
    (i1 μ X M I s).aestronglyMeasurable (Eventually.of_forall (fun x z hz ↦
      (bound_1 z (X x)).trans (show 12*|z| *moment 3*(X x)^2 ≤ 12*(|s|+1)*moment 3*(X x)^2
      by have := moment_nn 3;gcongr;exact B z hz)))
    (I.const_mul (12*(|s|+1)*moment 3)) (Eventually.of_forall (fun x z _ ↦ by
      simpa only [Function.comp_def,one_mul] using (dK (z*X x)).comp z ((hasDerivAt_id' z).mul_const (X x))))).2

theorem source1_d (s : ℝ) : HasDerivAt (source1 μ X) (source2 μ X s) s := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall (fun z ↦(i1 μ X M I z).aestronglyMeasurable)) (i1 μ X M I s)
    (i2 μ X M I s).aestronglyMeasurable (Eventually.of_forall (fun x z _ ↦bound_2 z (X x)))
    (I.const_mul (36*moment 3)) (Eventually.of_forall (fun x z _ ↦ by
      apply (((dK1 (z*X x)).comp z ((hasDerivAt_id' z).mul_const (X x))).mul_const (X x)).congr_deriv;ring))).2

theorem measured {s : ℝ} : (s^2*source2 μ X s+3*s*source1 μ X s)/16=sourceJ μ X s := by
  unfold source2 source1 sourceJ
  rw [←integral_const_mul,←integral_const_mul,←integral_add ((i2 μ X M I s).const_mul _) ((i1 μ X M I s).const_mul _),
    ←integral_div]
  apply integral_congr_ae;filter_upwards with x;unfold J;ring
#print axioms source1_d
#print axioms measured
end AdS5CFT4.Localization.MassCoupling

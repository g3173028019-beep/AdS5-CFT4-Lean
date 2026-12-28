import AdS5CFT4.Perturbative.QSCOmegaPfaffianPhysical
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! The naturally allowed square-root branch endpoints do not
invalidate the actual two-cut Fubini step. The diagonal kernel
|x-y|^{-1/2} is genuinely integrable on the compact rectangle;
uniform fiber estimates use exact translation of the real integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex MeasureTheory Set Filter
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

def omegaHalfSing(t:ℝ):ℝ:=(Real.sqrt |t|)⁻¹

theorem omega_half_nonneg(t:ℝ):0≤omegaHalfSing t:=inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem omega_half_measurable:Measurable omegaHalfSing:=by
  unfold omegaHalfSing
  exact (Real.continuous_sqrt.measurable.comp continuous_abs.measurable).inv

theorem omega_half_locally_integrable:LocallyIntegrable omegaHalfSing volume:=by
  apply locallyIntegrable_of_norm_le_rpow (C:=1) (α:=(1/2:ℝ))
  · norm_num
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (omega_half_nonneg x),one_mul]
    unfold omegaHalfSing
    rw [Real.sqrt_eq_rpow,Real.norm_eq_abs,Real.rpow_neg (abs_nonneg x)]
  · exact omega_half_measurable.aestronglyMeasurable
  · simp

theorem omega_half_fiber(a b x:ℝ)(A:a≤b):
    Integrable (fun y=>omegaHalfSing (y-x)) (cutMeasure a b):=by
  have H:IntegrableOn omegaHalfSing (Icc (a-x) (b-x)):=
    omega_half_locally_integrable.integrableOn_isCompact isCompact_Icc
  have I:IntervalIntegrable omegaHalfSing volume (a-x) (b-x):=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2 H
  have J:=I.comp_sub_right x
  rw [sub_add_cancel,sub_add_cancel] at J
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le A).1 J

theorem omega_half_fiber_bound(a b x:ℝ)(X:x∈Icc a b):
    (∫y,omegaHalfSing (y-x) ∂cutMeasure a b)≤
      ∫y,omegaHalfSing y ∂cutMeasure (-(b-a)) (b-a):=by
  have A:a≤b:=X.1.trans X.2
  have I:=intervalIntegral.integral_comp_sub_right (a:=a) (b:=b) omegaHalfSing x
  rw [intervalIntegral.integral_of_le A,intervalIntegral.integral_of_le (by linarith:a-x≤b-x),
    ←integral_Icc_eq_integral_Ioc,←integral_Icc_eq_integral_Ioc] at I
  change (∫y in Icc a b,omegaHalfSing (y-x))≤_
  rw [I]
  apply setIntegral_mono_set
    (omega_half_locally_integrable.integrableOn_isCompact isCompact_Icc)
  · exact ae_of_all _ omega_half_nonneg
  · exact ae_of_all _ (fun y Y=>⟨by linarith [Y.1,X.2],by linarith [Y.2,X.1]⟩)

theorem omega_half_double(a b:ℝ)(A:a≤b):
    Integrable (fun p:ℝ×ℝ=>omegaHalfSing (p.2-p.1))
      ((cutMeasure a b).prod (cutMeasure a b)):=by
  have M:AEStronglyMeasurable (fun p:ℝ×ℝ=>omegaHalfSing (p.2-p.1))
      ((cutMeasure a b).prod (cutMeasure a b)):=
    (omega_half_measurable.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable
  apply (integrable_prod_iff M).2
  constructor
  · exact ae_of_all _ (fun x=>omega_half_fiber a b x A)
  · apply (integrable_const (∫y,omegaHalfSing y ∂cutMeasure (-(b-a)) (b-a))).mono'
      M.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with x X
    have E:(∫y,‖omegaHalfSing (y-x)‖ ∂cutMeasure a b)=
      ∫y,omegaHalfSing (y-x) ∂cutMeasure a b:=by
      apply integral_congr_ae
      filter_upwards with y
      exact Real.norm_of_nonneg (omega_half_nonneg _)
    rw [E,Real.norm_of_nonneg (integral_nonneg (fun _=>omega_half_nonneg _))]
    exact omega_half_fiber_bound a b x X

#print axioms omega_half_double
end AdS5CFT4.Perturbative.QSC.MixedQ

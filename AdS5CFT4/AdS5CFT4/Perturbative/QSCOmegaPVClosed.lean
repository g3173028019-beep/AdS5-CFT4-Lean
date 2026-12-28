import AdS5CFT4.Perturbative.QSCOmegaTranslatedPV
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual subtracted PV has a continuous extension through
both square-root endpoints. Movable diagonal continuity uses
translated DCT, and the logarithmic finite-interval term is
harmless exactly when the source vanishes at the endpoints. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem omega_sub_closed_cont(a b:ℝ)(A:a≤b)(F:ℝ→Mat4)(H:ContinuousOn F (Icc a b))
    (M:ℝ)(M0:0≤M)(B:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    ContinuousOn (fun x=>∫y,omegaSubPV F x y ∂cutMeasure a b) (Icc a b):=by
  have E:ContinuousOn (fun x=>∫v,omegaShiftAtom a b F x v ∂cutMeasure (-(b-a)) (b-a)) (Icc a b):=by
    intro x X
    apply tendsto_integral_filter_of_dominated_convergence
      (μ:=cutMeasure (-(b-a)) (b-a)) (fun v=>M*omegaHalfSing v)
    · exact Eventually.of_forall (fun z=>(omega_shift_measurable a b A F H z).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with z Z
      exact ae_of_all _ (omega_shift_bound a b F M M0 B z Z)
    · exact (omega_half_locally_integrable.integrableOn_isCompact isCompact_Icc).const_mul M
    · filter_upwards [Measure.ae_ne (cutMeasure (-(b-a)) (b-a)) (a-x),
        Measure.ae_ne (cutMeasure (-(b-a)) (b-a)) (b-x)] with v V W
      exact (omega_shift_tendsto a b A F H x v V W).mono_left nhdsWithin_le_nhds
  exact E.congr (fun x X=>omega_shift_measure a b F x X)

theorem sqrt_log_abs_tendsto_zero:
    Tendsto (fun s:ℝ=>Real.sqrt s*|Real.log s|) (𝓝[>] 0) (𝓝 0):=by
  have H:=tendsto_log_mul_rpow_nhdsGT_zero (r:=1/2) (by norm_num)
  have J:=H.abs
  simp only [abs_zero] at J
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with s S
  have S0:0≤s:=le_of_lt S
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg S0 _),Real.sqrt_eq_rpow,mul_comm]

#print axioms omega_sub_closed_cont
#print axioms sqrt_log_abs_tendsto_zero
end AdS5CFT4.Perturbative.QSC.MixedQ

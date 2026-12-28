import AdS5CFT4.Perturbative.QSCOmegaEndpointCauchy

/-! Actual endpoint integral DCT after explicit pointwise controls. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem omega_endpoint_cauchy_limit(a b x M:ℝ)(F:ℝ→Mat4)(X:x∈Icc a b)
    (C : ContinuousOn F (Icc a b))(Z:F x=0)(M0:0≤M)
    (H:∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    Tendsto (fun e:ℝ=>omegaCauchy a b F ((x:ℂ)+I*(e:ℂ))) (𝓝 0)
      (𝓝 (∫y,omegaSubPV F x y ∂cutMeasure a b)):=by
  unfold omegaCauchy
  have M1:∀ᶠe:ℝ in 𝓝 0,AEStronglyMeasurable
      (omegaCauchyAtom F ((x:ℂ)+I*(e:ℂ))) (cutMeasure a b):=
    Eventually.of_forall (fun e=>omega_endpoint_atom_meas a b F C _)
  have B1:∀ᶠe:ℝ in 𝓝 0,∀ᵐy ∂cutMeasure a b,
      ‖omegaCauchyAtom F ((x:ℂ)+I*(e:ℂ)) y‖≤M*omegaHalfSing (y-x):=by
    apply Eventually.of_forall
    intro e
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with y Y
    exact omega_endpoint_cauchy_bound F x y e M Z M0 (H y Y)
  have B2:Integrable (fun y=>M*omegaHalfSing (y-x)) (cutMeasure a b):=
    (omega_half_fiber a b x (X.1.trans X.2)).const_mul M
  have L:∀ᵐy ∂cutMeasure a b,Tendsto (fun e:ℝ=>omegaCauchyAtom F ((x:ℂ)+I*(e:ℂ)) y)
      (𝓝 0) (𝓝 (omegaSubPV F x y)):=by
    filter_upwards [Measure.ae_ne (cutMeasure a b) x] with y Y
    exact omega_endpoint_atom_limit F x y Y Z
  exact tendsto_integral_filter_of_dominated_convergence _ M1 B1 B2 L

theorem omega_endpoint_field_limit(a b x M:ℝ)(F:ℝ→Mat4)(X:x∈Icc a b)
    (C : ContinuousOn F (Icc a b))(Z:F x=0)(M0:0≤M)
    (H:∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|)(W:Mat4)(c:ℂ):
    Tendsto (fun e:ℝ=>omegaField a b W c F ((x:ℂ)+I*(e:ℂ))) (𝓝 0)
      (𝓝 (omegaRegular a b W c F x)):=by
  have R:=((omega_endpoint_cauchy_limit a b x M F X C Z M0 H).const_smul c).const_add W
  unfold omegaField omegaRegular
  simpa only [Z,smul_zero,add_zero] using R

#print axioms omega_endpoint_cauchy_limit
#print axioms omega_endpoint_field_limit
end AdS5CFT4.Perturbative.QSC.MixedQ

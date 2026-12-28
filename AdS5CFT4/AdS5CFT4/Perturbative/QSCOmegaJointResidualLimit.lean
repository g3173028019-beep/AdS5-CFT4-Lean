import AdS5CFT4.Perturbative.QSCOmegaJointCauchyResidual

/-! True complex residual tends to the ordinary subtracted PV
along arbitrary simultaneous real/imaginary variations within
the closed compact real cut. This is an unrestricted
two-coordinate DCT, not a limit along vertical curves only. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem omega_joint_shifted_limit(a b x M:ℝ)(F:ℝ→Mat4)(X:x∈Icc a b)
    (C : ContinuousOn F (Icc a b))(M0:0≤M)
    (H:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    Tendsto (fun p:ℝ×ℝ=>∫v,omegaShiftComplex a b F p.1 p.2 v ∂cutMeasure (-(b-a)) (b-a))
      (𝓝[Icc a b ×ˢ univ] (x,0)) (𝓝 (∫v,omegaShiftAtom a b F x v ∂cutMeasure (-(b-a)) (b-a))):=by
  apply tendsto_integral_filter_of_dominated_convergence (μ:=cutMeasure (-(b-a)) (b-a))
    (fun v=>M*omegaHalfSing v)
  · exact Eventually.of_forall (fun p=>
      (omega_shift_complex_meas a b (X.1.trans X.2) F C p.1 p.2).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with p P
    exact ae_of_all _ (omega_shift_complex_bound a b F M M0 H p.1 p.2 P.1)
  · exact (omega_half_locally_integrable.integrableOn_isCompact isCompact_Icc).const_mul M
  · filter_upwards [Measure.ae_ne (cutMeasure (-(b-a)) (b-a)) (a-x),
      Measure.ae_ne (cutMeasure (-(b-a)) (b-a)) (b-x),
      Measure.ae_ne (cutMeasure (-(b-a)) (b-a)) 0] with v V W N
    exact (omega_shift_complex_tendsto a b (X.1.trans X.2) F C x v V W N).mono_left nhdsWithin_le_nhds

theorem omega_joint_subcomplex_limit(a b x M:ℝ)(F:ℝ→Mat4)(X:x∈Icc a b)
    (C : ContinuousOn F (Icc a b))(M0:0≤M)
    (H:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    Tendsto (fun p:ℝ×ℝ=>∫y,omegaSubComplex F p.1 p.2 y ∂cutMeasure a b)
      (𝓝[Icc a b ×ˢ univ] (x,0)) (𝓝 (∫y,omegaSubPV F x y ∂cutMeasure a b)):=by
  rw [omega_shift_measure a b F x X]
  apply (omega_joint_shifted_limit a b x M F X C M0 H).congr'
  filter_upwards [self_mem_nhdsWithin] with p P
  exact (omega_shift_complex_measure a b F p.1 p.2 P.1).symm

#print axioms omega_joint_subcomplex_limit
end AdS5CFT4.Perturbative.QSC.MixedQ

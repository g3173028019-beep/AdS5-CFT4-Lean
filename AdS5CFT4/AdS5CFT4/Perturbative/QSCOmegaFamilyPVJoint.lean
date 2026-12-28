import AdS5CFT4.Perturbative.QSCOmegaFamilySelection

/-! In a compact family, move the REAL PV singularity and the
analytic parameter simultaneously. The translated integral has one
majorant independent of both; continuity is actual in product
topology, including moving branch-point evaluations. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem omega_family_extend_cont(a b:ℝ)(A:a≤b)(F:E→ℝ→Mat4)
    (C:ContinuousOn (fun q:E × ℝ=>F q.1 q.2) (univ ×ˢ Icc a b)):
    Continuous (fun q:E × ℝ=>omegaExtend a b (F q.1) q.2):=
  C.comp_continuous (continuous_fst.prodMk ((omega_clamp_cont a b).comp continuous_snd))
    (fun q=>⟨mem_univ _,omega_clamp_mem a b q.2 A⟩)

theorem omega_family_shift_raw_cont(a b:ℝ)(A:a≤b)(F:E→ℝ→Mat4)
    (C:ContinuousOn (fun q:E × ℝ=>F q.1 q.2) (univ ×ˢ Icc a b))(v:ℝ):
    Continuous (fun q:E × ℝ=>omegaSubPV (omegaExtend a b (F q.1)) q.2 (v+q.2)):=by
  have X:=omega_family_extend_cont a b A F C
  have H:Continuous (fun q:E × ℝ=>omegaExtend a b (F q.1) (v+q.2)):=
    X.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
  have K:(fun q:E × ℝ=>((q.2:ℂ)-((v+q.2:ℝ):ℂ))⁻¹)=(fun _=> (-(v:ℂ))⁻¹):=by
    funext q
    congr 1
    push_cast
    ring
  unfold omegaSubPV
  rw [show (fun q:E × ℝ=>((q.2:ℂ)-((v+q.2:ℝ):ℂ))⁻¹ • (omegaExtend a b (F q.1) (v+q.2)-omegaExtend a b (F q.1) q.2))=
      (fun q:E × ℝ=>(-(v:ℂ))⁻¹ • (omegaExtend a b (F q.1) (v+q.2)-omegaExtend a b (F q.1) q.2)) from by
    funext q;rw [congrFun K q]]
  exact (H.sub X).const_smul ((-(v:ℂ))⁻¹)

theorem omega_family_shift_tendsto(a b:ℝ)(A:a≤b)(F:E→ℝ→Mat4)
    (C:ContinuousOn (fun q:E × ℝ=>F q.1 q.2) (univ ×ˢ Icc a b))
    (x:E × ℝ)(v:ℝ)(V:v≠a-x.2)(W:v≠b-x.2):
    Tendsto (fun q:E × ℝ=>omegaShiftAtom a b (F q.1) q.2 v) (𝓝 x)
      (𝓝 (omegaShiftAtom a b (F x.1) x.2 v)):=by
  by_cases D:v∈Icc (a-x.2) (b-x.2)
  · have J:∀ᶠq:E × ℝ in 𝓝 x,a-q.2<v:=((continuous_const.sub continuous_snd).continuousAt.eventually_lt continuousAt_const)
      (lt_of_le_of_ne D.1 (Ne.symm V))
    have K:∀ᶠq:E × ℝ in 𝓝 x,v<b-q.2:=continuousAt_const.eventually_lt
      (continuous_const.sub continuous_snd).continuousAt (lt_of_le_of_ne D.2 W)
    rw [omegaShiftAtom,indicator_of_mem D]
    apply (omega_family_shift_raw_cont a b A F C v).continuousAt.tendsto.congr'
    filter_upwards [J,K] with q Q Y
    change omegaSubPV (omegaExtend a b (F q.1)) q.2 (v+q.2)=omegaShiftAtom a b (F q.1) q.2 v
    rw [omegaShiftAtom,indicator_of_mem (show v∈Icc (a-q.2) (b-q.2) from ⟨Q.le,Y.le⟩)]
  · have L:v<a-x.2∨b-x.2<v:=by
      simp only [mem_Icc,not_and_or,not_le] at D
      exact D
    have J:∀ᶠq:E × ℝ in 𝓝 x,v∉Icc (a-q.2) (b-q.2):=by
      rcases L with L|L
      · filter_upwards [continuousAt_const.eventually_lt (continuous_const.sub continuous_snd).continuousAt L] with q Q
        exact fun Y=>not_lt_of_ge Y.1 Q
      · filter_upwards [(continuous_const.sub continuous_snd).continuousAt.eventually_lt continuousAt_const L] with q Q
        exact fun Y=>not_lt_of_ge Y.2 Q
    rw [omegaShiftAtom,indicator_of_notMem D]
    apply tendsto_const_nhds.congr'
    filter_upwards [J] with q Q
    change (0:Mat4)=omegaShiftAtom a b (F q.1) q.2 v
    rw [omegaShiftAtom,indicator_of_notMem Q]

theorem omega_family_subPV_joint(a b:ℝ)(A:a≤b)(F:E→ℝ→Mat4)
    (C:ContinuousOn (fun q:E × ℝ=>F q.1 q.2) (univ ×ˢ Icc a b))
    (M:ℝ)(M0:0≤M)(H:∀p:E,∀x∈Icc a b,∀y∈Icc a b,‖F p y-F p x‖≤M*Real.sqrt |y-x|):
    ContinuousOn (fun q:E × ℝ=>∫y,omegaSubPV (F q.1) q.2 y ∂cutMeasure a b) (univ ×ˢ Icc a b):=by
  let K:Set (E × ℝ):=univ ×ˢ Icc a b
  have T:ContinuousOn (fun q:E × ℝ=>∫v,omegaShiftAtom a b (F q.1) q.2 v ∂cutMeasure (-(b-a)) (b-a)) K:=by
    intro x X
    apply tendsto_integral_filter_of_dominated_convergence
      (μ:=cutMeasure (-(b-a)) (b-a)) (fun v=>M*omegaHalfSing v)
    · exact Eventually.of_forall (fun q=>(omega_shift_measurable a b A (F q.1)
        (compact_cut_family_fiber_cont a b F C q.1) q.2).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with q Q
      exact ae_of_all _ (omega_shift_bound a b (F q.1) M M0 (H q.1) q.2 Q.2)
    · exact (omega_half_locally_integrable.integrableOn_isCompact isCompact_Icc).const_mul M
    · filter_upwards [Measure.ae_ne (cutMeasure (-(b-a)) (b-a)) (a-x.2),
        Measure.ae_ne (cutMeasure (-(b-a)) (b-a)) (b-x.2)] with v V W
      exact (omega_family_shift_tendsto a b A F C x v V W).mono_left nhdsWithin_le_nhds
  exact T.congr (fun q Q=>omega_shift_measure a b (F q.1) q.2 Q.2)

#print axioms omega_family_subPV_joint
end AdS5CFT4.Perturbative.QSC.MixedQ

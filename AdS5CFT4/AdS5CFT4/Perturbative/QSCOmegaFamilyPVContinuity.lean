import AdS5CFT4.Perturbative.QSCNormalizedRootFamily

/-! True continuity of physical finite-cut integrals in compact
parameters, and the singular PV at each fixed cut point under
the derived common half-Hölder bound. The latter is a genuine
parameter DCT with fixed original real integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem compact_cut_family_fiber_cont {Y:Type*} [TopologicalSpace Y](a b:ℝ)(F:E→ℝ→Y)
    (C : ContinuousOn (fun p : E × ℝ => F p.1 p.2) (univ ×ˢ Icc a b))(x:E):
    ContinuousOn (F x) (Icc a b):=
  C.comp (continuousOn_const.prodMk continuousOn_id) (fun t T=>⟨mem_univ _,T⟩)

theorem compact_cut_family_point_cont {Y:Type*} [TopologicalSpace Y](a b t:ℝ)(F:E→ℝ→Y)
    (C : ContinuousOn (fun p : E × ℝ => F p.1 p.2) (univ ×ˢ Icc a b))(T:t∈Icc a b):
    Continuous (fun x:E=>F x t):=
  C.comp_continuous (continuous_id.prodMk continuous_const) (fun x=>⟨mem_univ _,T⟩)

theorem compact_cut_family_integral_cont {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y](a b:ℝ)(F:E→ℝ→Y)
    (C : ContinuousOn (fun p : E × ℝ => F p.1 p.2) (univ ×ˢ Icc a b)):
    Continuous (fun x:E=>∫y,F x y ∂cutMeasure a b):=by
  have K:IsCompact (univ ×ˢ Icc a b:Set (E × ℝ)):=isCompact_univ.prod isCompact_Icc
  obtain ⟨M,B⟩:=K.exists_bound_of_continuousOn C
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (μ:=cutMeasure a b) (fun _=>M)
  · exact Eventually.of_forall (fun p=>(compact_cut_family_fiber_cont a b F C p).aestronglyMeasurable measurableSet_Icc)
  · exact Eventually.of_forall (fun p=>by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with y Y
      exact B (p,y) ⟨mem_univ _,Y⟩)
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with y Y
    exact (compact_cut_family_point_cont a b y F C Y).continuousAt.tendsto

theorem omega_family_subPV_cont(a b t M:ℝ)(T:t∈Icc a b)(F:E→ℝ→Mat4)
    (C : ContinuousOn (fun p : E × ℝ => F p.1 p.2) (univ ×ˢ Icc a b))
    (M0:0≤M)(H:∀p: E,∀x∈Icc a b,∀y∈Icc a b,‖F p y-F p x‖≤M*Real.sqrt |y-x|):
    Continuous (fun p:E=>∫y,omegaSubPV (F p) t y ∂cutMeasure a b):=by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_integral_filter_of_dominated_convergence (μ:=cutMeasure a b) (fun y=>M*omegaHalfSing (y-t))
  · exact Eventually.of_forall (fun x=>(omega_sub_holder_fiber a b (F x)
      (compact_cut_family_fiber_cont a b F C x) t M T M0 (H x t T)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun x=>by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with y Y
      exact omega_sub_holder_bound (F x) t y M M0 (H x t T y Y))
  · exact (omega_half_fiber a b t (T.1.trans T.2)).const_mul M
  · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with y Y
    have P:=compact_cut_family_point_cont a b y F C Y
    have Q:=compact_cut_family_point_cont a b t F C T
    have K:Continuous (fun p:E=>omegaSubPV (F p) t y):=
      (P.sub Q).const_smul (((t:ℂ)-(y:ℂ))⁻¹)
    exact K.continuousAt.tendsto

theorem omega_family_regular_cont(a b t M:ℝ)(T:t∈Icc a b)(F:E→ℝ→Mat4)(W:E→Mat4)(c:ℂ)
    (C : ContinuousOn (fun p : E × ℝ => F p.1 p.2) (univ ×ˢ Icc a b))(WC:Continuous W)
    (M0:0≤M)(H:∀p: E,∀x∈Icc a b,∀y∈Icc a b,‖F p y-F p x‖≤M*Real.sqrt |y-x|):
    Continuous (fun p:E=>omegaRegular a b (W p) c (F p) t):=by
  have L:=omega_family_subPV_cont a b t M T F C M0 H
  have P:=compact_cut_family_point_cont a b t F C T
  have Q:Continuous (fun p:E=>(Omega.PVlog a b t:ℂ) • F p t):=P.const_smul (Omega.PVlog a b t:ℂ)
  have J:Continuous (fun p:E=>c • ((∫y,omegaSubPV (F p) t y ∂cutMeasure a b)+(Omega.PVlog a b t:ℂ) • F p t)):=
    (L.add Q).const_smul c
  exact WC.add J

#print axioms compact_cut_family_integral_cont
#print axioms omega_family_regular_cont
end AdS5CFT4.Perturbative.QSC.MixedQ

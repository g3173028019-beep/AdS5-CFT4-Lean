import AdS5CFT4.Perturbative.QSCOmegaJointConstantLimit

/-! Actual full complex Cauchy limit on each open cut bank.
The regular PV and the local ±iπ density term follow from
two-coordinate dominated convergence and the exact constant
atom, with no restriction to vertical approaches. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem omega_complex_const_split(a b:ℝ)(F:ℝ→Mat4)(C : ContinuousOn F (Icc a b))(x e:ℝ)(E:e≠0):
    omegaCauchy a b F ((x:ℂ)+I*(e:ℂ))=
      (∫y,omegaSubComplex F x e y ∂cutMeasure a b)+scalarCauchyConst a b x e • F x:=by
  let z:ℂ:=(x:ℂ)+I*(e:ℂ)
  have Z(y:ℝ):z≠(y:ℂ):=by
    intro Q
    have L:=congrArg Complex.im Q
    simp [z,Complex.add_im,Complex.mul_im,E] at L
  have K:ContinuousOn (fun y:ℝ=>(z-(y:ℂ))⁻¹) (Icc a b):=
    (continuous_const.sub Complex.continuous_ofReal).continuousOn.inv₀ (fun y _=>sub_ne_zero.mpr (Z y))
  have L:Integrable (omegaSubComplex F x e) (cutMeasure a b):=
    (K.smul (C.sub continuous_const.continuousOn)).integrableOn_Icc
  have R:Integrable (fun y:ℝ=>(z-(y:ℂ))⁻¹ • F x) (cutMeasure a b):=
    (K.smul continuous_const.continuousOn).integrableOn_Icc
  unfold scalarCauchyConst omegaCauchy
  change (∫y,omegaCauchyAtom F z y ∂cutMeasure a b)=
    (∫y,omegaSubComplex F x e y ∂cutMeasure a b)+
      (∫y,(z-(y:ℂ))⁻¹ ∂cutMeasure a b) • F x
  rw [←integral_smul_const,←integral_add L R]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  unfold omegaCauchyAtom omegaSubComplex
  dsimp only [Pi.add_apply]
  change _=(z-(y:ℂ))⁻¹ • (F y-F x)+(z-(y:ℂ))⁻¹ • F x
  rw [←smul_add,sub_add_cancel]

theorem upperParam_interior_filter(a b x:ℝ)(X:x∈Ioo a b):
    (𝓝[upperParam] (x,0))≤𝓝[Icc a b ×ˢ univ] (x,0):=by
  have E:∀ᶠp:ℝ×ℝ in 𝓝 (x,(0:ℝ)),p.1∈Ioo a b:=
    (continuous_fst.continuousAt.tendsto).eventually (isOpen_Ioo.mem_nhds X)
  have H:Tendsto (id:ℝ×ℝ→ℝ×ℝ) (𝓝[upperParam] (x,0)) (𝓝[Icc a b ×ˢ univ] (x,0)):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [E.filter_mono nhdsWithin_le_nhds] with p P
    exact ⟨Ioo_subset_Icc_self P,mem_univ _⟩
  exact tendsto_id'.mp H

theorem omega_joint_cauchy_upper(a b x M:ℝ)(F:ℝ→Mat4)(X:x∈Ioo a b)
    (C : ContinuousOn F (Icc a b))(M0:0≤M)
    (H:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    Tendsto (fun p:ℝ×ℝ=>omegaCauchy a b F ((p.1:ℂ)+I*(p.2:ℂ)))
      (𝓝[upperParam] (x,0))
      (𝓝 ((∫y,omegaSubPV F x y ∂cutMeasure a b)+((Omega.PVlog a b x:ℂ)-I*Real.pi) • F x)):=by
  have T:=(omega_joint_subcomplex_limit a b x M F (Ioo_subset_Icc_self X) C M0 H).mono_left
    (upperParam_interior_filter a b x X)
  have Q:Tendsto (fun p:ℝ×ℝ=>F p.1) (𝓝[upperParam] (x,0)) (𝓝 (F x)):=by
    exact (C.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds X) Ioo_subset_Icc_self)).tendsto.comp
      (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have U:=T.add ((joint_cauchy_const_upper a b x X).smul Q)
  apply U.congr'
  filter_upwards [self_mem_nhdsWithin] with p P
  exact (omega_complex_const_split a b F C p.1 p.2 (ne_of_gt P)).symm

#print axioms omega_complex_const_split
#print axioms omega_joint_cauchy_upper
end AdS5CFT4.Perturbative.QSC.MixedQ

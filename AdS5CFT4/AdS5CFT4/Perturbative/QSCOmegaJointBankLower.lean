import AdS5CFT4.Perturbative.QSCOmegaJointBankLimit

/-! Lower-bank sign follows from actual conjugation of the
scalar constant Cauchy kernel, not by conjugating the generally
complex physical matrix density. The moving-density residual is
the very same independent joint limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory
open scoped Matrix.Norms.Elementwise ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false

def lowerParam:Set (ℝ×ℝ):={p|p.2<0}

theorem scalar_cauchy_const_conj(a b x e:ℝ):
    scalarCauchyConst a b x (-e)=conj (scalarCauchyConst a b x e):=by
  unfold scalarCauchyConst
  rw [←integral_conj]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y _
  simp [map_inv₀,map_sub,map_add,map_mul,conj_I,neg_mul]

theorem lower_to_upper_param(x:ℝ):
    Tendsto (fun p:ℝ×ℝ=>(p.1,-p.2)) (𝓝[lowerParam] (x,0)) (𝓝[upperParam] (x,0)):=by
  have A:Continuous (fun p:ℝ×ℝ=>(p.1,-p.2)):=by fun_prop
  have L:Tendsto (fun p:ℝ×ℝ=>(p.1,-p.2)) (𝓝[lowerParam] (x,0)) (𝓝 (x,0)):=by
    simpa using A.continuousAt.tendsto.mono_left (show 𝓝[lowerParam] (x,0)≤𝓝 (x,0) from nhdsWithin_le_nhds)
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ L
  filter_upwards [self_mem_nhdsWithin] with p P
  change 0< -p.2
  exact neg_pos.mpr (show p.2<0 from P)

theorem joint_cauchy_const_lower(a b x:ℝ)(X:x∈Ioo a b):
    Tendsto (fun p:ℝ×ℝ=>scalarCauchyConst a b p.1 p.2) (𝓝[lowerParam] (x,0))
      (𝓝 ((Omega.PVlog a b x:ℂ)+I*Real.pi)):=by
  have J:=Complex.continuous_conj.continuousAt.tendsto.comp ((joint_cauchy_const_upper a b x X).comp
    (lower_to_upper_param x))
  have E:conj ((Omega.PVlog a b x:ℂ)-I*Real.pi)=
      (Omega.PVlog a b x:ℂ)+I*Real.pi:=by simp [sub_eq_add_neg]
  rw [E] at J
  apply J.congr
  intro p
  change conj (scalarCauchyConst a b p.1 (-p.2))=scalarCauchyConst a b p.1 p.2
  rw [scalar_cauchy_const_conj,conj_conj]

theorem lowerParam_interior_filter(a b x:ℝ)(X:x∈Ioo a b):
    (𝓝[lowerParam] (x,0))≤𝓝[Icc a b ×ˢ univ] (x,0):=by
  have E:∀ᶠp:ℝ×ℝ in 𝓝 (x,(0:ℝ)),p.1∈Ioo a b:=
    (continuous_fst.continuousAt.tendsto).eventually (isOpen_Ioo.mem_nhds X)
  have H:Tendsto (id:ℝ×ℝ→ℝ×ℝ) (𝓝[lowerParam] (x,0)) (𝓝[Icc a b ×ˢ univ] (x,0)):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [E.filter_mono nhdsWithin_le_nhds] with p P
    exact ⟨Ioo_subset_Icc_self P,mem_univ _⟩
  exact tendsto_id'.mp H

theorem omega_joint_cauchy_lower(a b x M:ℝ)(F:ℝ→Mat4)(X:x∈Ioo a b)
    (C : ContinuousOn F (Icc a b))(M0:0≤M)
    (H:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    Tendsto (fun p:ℝ×ℝ=>omegaCauchy a b F ((p.1:ℂ)+I*(p.2:ℂ)))
      (𝓝[lowerParam] (x,0))
      (𝓝 ((∫y,omegaSubPV F x y ∂cutMeasure a b)+((Omega.PVlog a b x:ℂ)+I*Real.pi) • F x)):=by
  have T:=(omega_joint_subcomplex_limit a b x M F (Ioo_subset_Icc_self X) C M0 H).mono_left
    (lowerParam_interior_filter a b x X)
  have Q:Tendsto (fun p:ℝ×ℝ=>F p.1) (𝓝[lowerParam] (x,0)) (𝓝 (F x)):=
    (C.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds X) Ioo_subset_Icc_self)).tendsto.comp
      (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have U:=T.add ((joint_cauchy_const_lower a b x X).smul Q)
  apply U.congr'
  filter_upwards [self_mem_nhdsWithin] with p P
  exact (omega_complex_const_split a b F C p.1 p.2 (ne_of_lt P)).symm

#print axioms joint_cauchy_const_lower
#print axioms omega_joint_cauchy_lower
end AdS5CFT4.Perturbative.QSC.MixedQ

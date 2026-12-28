import AdS5CFT4.Perturbative.QSCOmegaFamilyPVJoint

/-! The branch-point logarithm is jointly continuous even when both
the physical cut parameter and the endpoint vary in a family. Since
the endpoints coalesce for every member and the density obeys one
uniform half-Hölder bound, the endpoint term is uniformly negligible. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false
variable {E:Type*} [PseudoMetricSpace E] [CompactSpace E]

theorem sqrt_log_closed_tendsto_zero:
    Tendsto (fun s:ℝ=>Real.sqrt s*|Real.log s|) (𝓝[≥] 0) (𝓝 0):=by
  have H:ContinuousWithinAt (fun s:ℝ=>Real.sqrt s*|Real.log s|) (Ici 0) 0:=by
    rw [←continuousWithinAt_sdiff_singleton (y:=(0:ℝ))]
    have K:Ici (0:ℝ)\{0}=Ioi 0:=by ext s; simp [lt_iff_le_and_ne,ne_comm]
    rw [K]
    simpa only [ContinuousWithinAt,Real.sqrt_zero,zero_mul] using sqrt_log_abs_tendsto_zero
  simpa only [ContinuousWithinAt,Real.sqrt_zero,zero_mul] using H

theorem omega_family_log_joint(a b e:ℝ)(F:E→ℝ→Mat4)
    (C:ContinuousOn (fun q:E × ℝ=>F q.1 q.2) (univ ×ˢ Icc a b))
    (Z:∀p:E,F p e=0)(M:ℝ)(M0:0≤M)
    (H:∀p:E,∀t∈Icc a b,‖F p t-F p e‖≤M*Real.sqrt |t-e|):
    ContinuousOn (fun q:E × ℝ=>(Real.log ((q.2-e)^2):ℂ) • F q.1 q.2) (univ ×ˢ Icc a b):=by
  let K:Set (E × ℝ):=univ ×ˢ Icc a b
  intro x X
  by_cases J:x.2=e
  · change Tendsto (fun q:E × ℝ=>(Real.log ((q.2-e)^2):ℂ) • F q.1 q.2) (𝓝[K] x)
      (𝓝 ((Real.log ((x.2-e)^2):ℂ) • F x.1 x.2))
    rw [J,Z,smul_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have S:Tendsto (fun q:E × ℝ=>|q.2-e|) (𝓝[K] x) (𝓝[≥] 0):=by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      · have V:ContinuousAt (fun q:E × ℝ=>|q.2-e|) x:=(continuous_snd.sub continuous_const).abs.continuousAt
        simpa only [J,sub_self,abs_zero] using V.tendsto.mono_left nhdsWithin_le_nhds
      · exact Eventually.of_forall (fun q=>abs_nonneg (q.2-e))
    have V:=((sqrt_log_closed_tendsto_zero.comp S).const_mul (2*M))
    simp only [mul_zero,Function.comp_def] at V
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds V
      (Eventually.of_forall (fun _=>norm_nonneg _))
    filter_upwards [self_mem_nhdsWithin] with q Q
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,Real.log_pow]
    have L:=H q.1 q.2 Q.2
    rw [Z,sub_zero] at L
    rw [←Real.log_abs (q.2-e),abs_mul]
    norm_num only [Nat.cast_ofNat,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    calc
      _≤(2*abs (Real.log |q.2-e|))*(M*Real.sqrt |q.2-e|):=mul_le_mul_of_nonneg_left L (by positivity)
      _=_:=by ring
  · have L:ContinuousAt (fun q:E × ℝ=>Real.log ((q.2-e)^2)) x:=
      ((continuous_snd.sub continuous_const).pow 2).continuousAt.log (pow_ne_zero _ (sub_ne_zero.mpr J))
    exact (Complex.continuous_ofReal.continuousAt.comp L).continuousWithinAt.smul (C x X)

theorem omega_family_PVlog_joint(a b:ℝ)(A:a≤b)(F:E→ℝ→Mat4)
    (C:ContinuousOn (fun q:E × ℝ=>F q.1 q.2) (univ ×ˢ Icc a b))
    (Za:∀p:E,F p a=0)(Zb:∀p:E,F p b=0)(M:ℝ)(M0:0≤M)
    (H:∀p:E,∀x∈Icc a b,∀y∈Icc a b,‖F p y-F p x‖≤M*Real.sqrt |y-x|):
    ContinuousOn (fun q:E × ℝ=>(Omega.PVlog a b q.2:ℂ) • F q.1 q.2) (univ ×ˢ Icc a b):=by
  have L:=omega_family_log_joint a b a F C Za M M0 (fun p=>H p a ⟨le_rfl,A⟩)
  have R:=omega_family_log_joint a b b F C Zb M M0 (fun p=>H p b ⟨A,le_rfl⟩)
  apply ((L.sub R).const_smul (1/2:ℂ)).congr
  intro q Q
  unfold Omega.PVlog
  simp only [Pi.smul_apply,Pi.sub_apply]
  rw [←sub_smul,smul_smul,Complex.ofReal_div,Complex.ofReal_sub]
  congr 1
  push_cast
  ring

theorem omega_family_regular_joint(a b:ℝ)(A:a≤b)(F:E→ℝ→Mat4)(W:E→Mat4)(c:ℂ)
    (C:ContinuousOn (fun q:E × ℝ=>F q.1 q.2) (univ ×ˢ Icc a b))(WC:Continuous W)
    (Za:∀p:E,F p a=0)(Zb:∀p:E,F p b=0)(M:ℝ)(M0:0≤M)
    (H:∀p:E,∀x∈Icc a b,∀y∈Icc a b,‖F p y-F p x‖≤M*Real.sqrt |y-x|):
    ContinuousOn (fun q:E × ℝ=>omegaRegular a b (W q.1) c (F q.1) q.2) (univ ×ˢ Icc a b):=by
  have J:=omega_family_subPV_joint a b A F C M M0 H
  have K:=omega_family_PVlog_joint a b A F C Za Zb M M0 H
  exact (WC.comp continuous_fst).continuousOn.add ((J.add K).const_smul c)

#print axioms omega_family_log_joint
#print axioms omega_family_regular_joint
end AdS5CFT4.Perturbative.QSC.MixedQ

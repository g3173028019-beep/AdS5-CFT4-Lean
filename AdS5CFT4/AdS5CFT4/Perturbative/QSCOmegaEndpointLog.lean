import AdS5CFT4.Perturbative.QSCOmegaPVClosed

/-! At an actual coalescing-bank branch point the density
vanishes. The logarithmic term in the exact PV has a
continuous zero limit, unlike a constant-source finite-cut log. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem omega_log_endpoint_cont(a b e:ℝ)(E:e∈Icc a b)(F:ℝ→Mat4)
    (H:ContinuousOn F (Icc a b))(Z:F e=0)(M:ℝ)(M0:0≤M)
    (B:∀x∈Icc a b,‖F x-F e‖≤M*Real.sqrt |x-e|):
    ContinuousOn (fun x=>(Real.log ((x-e)^2):ℂ) • F x) (Icc a b):=by
  intro x X
  by_cases J:x=e
  · subst x
    rw [←continuousWithinAt_sdiff_singleton (y:=e)]
    change Tendsto (fun x=>(Real.log ((x-e)^2):ℂ) • F x) (𝓝[Icc a b\{e}] e)
      (𝓝 ((Real.log ((e-e)^2):ℂ) • F e))
    rw [Z,smul_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have S:Tendsto (fun x:ℝ=>|x-e|) (𝓝[Icc a b\{e}] e) (𝓝[>] 0):=by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      · have T:ContinuousAt (fun x:ℝ=>|x-e|) e:=(continuous_id.sub continuous_const).abs.continuousAt
        simpa using T.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x X
        exact abs_pos.mpr (sub_ne_zero.mpr (by simpa using X.2))
    have T:=((sqrt_log_abs_tendsto_zero.comp S).const_mul (2*M))
    simp only [mul_zero,Function.comp_def] at T
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T
      (Eventually.of_forall (fun _=>norm_nonneg _))
    filter_upwards [self_mem_nhdsWithin] with x X
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,Real.log_pow]
    have K:=B x X.1
    rw [Z,sub_zero] at K
    rw [←Real.log_abs (x-e),abs_mul]
    norm_num only [Nat.cast_ofNat,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    calc
      _≤(2*abs (Real.log |x-e|))*(M*Real.sqrt |x-e|):=mul_le_mul_of_nonneg_left K (by positivity)
      _=_:=by ring
  · have L:ContinuousAt (fun x:ℝ=>Real.log ((x-e)^2)) x:=
      ((continuous_id.sub continuous_const).pow 2).continuousAt.log (pow_ne_zero _ (sub_ne_zero.mpr J))
    exact (Complex.continuous_ofReal.continuousAt.comp L).continuousWithinAt.smul (H x X)

theorem omega_PVlog_closed_cont(a b:ℝ)(A:a≤b)(F:ℝ→Mat4)(H:ContinuousOn F (Icc a b))
    (Za:F a=0)(Zb:F b=0)(M:ℝ)(M0:0≤M)
    (B:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    ContinuousOn (fun x=>(Omega.PVlog a b x:ℂ) • F x) (Icc a b):=by
  have L:=omega_log_endpoint_cont a b a ⟨le_rfl,A⟩ F H Za M M0 (B a ⟨le_rfl,A⟩)
  have R:=omega_log_endpoint_cont a b b ⟨A,le_rfl⟩ F H Zb M M0 (B b ⟨A,le_rfl⟩)
  apply ((L.sub R).const_smul ((1/2:ℂ))).congr
  intro x X
  unfold Omega.PVlog
  simp only [Pi.smul_apply,Pi.sub_apply]
  rw [←sub_smul,smul_smul,Complex.ofReal_div,Complex.ofReal_sub]
  congr 1
  push_cast
  ring

theorem omega_regular_closed_cont(a b:ℝ)(A:a≤b)(F:ℝ→Mat4)(W:Mat4)(c:ℂ)
    (H:ContinuousOn F (Icc a b))(Za:F a=0)(Zb:F b=0)(M:ℝ)(M0:0≤M)
    (B:∀x∈Icc a b,∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    ContinuousOn (omegaRegular a b W c F) (Icc a b):=by
  have T:=omega_sub_closed_cont a b A F H M M0 B
  have U:=omega_PVlog_closed_cont a b A F H Za Zb M M0 B
  exact ((T.add U).const_smul c).const_add W

#print axioms omega_log_endpoint_cont
#print axioms omega_regular_closed_cont
end AdS5CFT4.Perturbative.QSC.MixedQ

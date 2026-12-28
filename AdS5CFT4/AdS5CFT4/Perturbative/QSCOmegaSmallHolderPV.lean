import AdS5CFT4.Perturbative.QSCFamilyFiniteDensity

/-! Actual physical subtracted PV regular part depends boundedly
on the half-Hölder seminorm for endpoint-zero densities. The
bound is uniform through both branch points and obtained from
the measured singular fibers and actual endpoint logarithm. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Matrix Complex Set Filter MeasureTheory Metric
open scoped Matrix.Norms.Elementwise Topology
set_option backward.isDefEq.respectTransparency false

theorem sqrt_log_abs_bound(L:ℝ)(L0:0≤L):
    ∃C:ℝ,0≤C∧∀s∈Icc (0:ℝ) L,Real.sqrt s*|Real.log s|≤C:=by
  have J:ContinuousOn (fun s:ℝ=>Real.sqrt s*|Real.log s|) (Icc 0 L):=by
    intro s S
    by_cases A:s=0
    · subst s
      have P:Tendsto (fun s:ℝ=>Real.sqrt s*|Real.log s|) (𝓝[Icc 0 L] 0) (𝓝 0):=
        sqrt_log_closed_tendsto_zero.mono_left (nhdsWithin_mono _ Icc_subset_Ici_self)
      simpa only [ContinuousWithinAt,Real.sqrt_zero,zero_mul] using P
    · exact (Real.continuous_sqrt.continuousAt.mul (Real.continuousAt_log A).abs).continuousWithinAt
  obtain ⟨C,H⟩:=isCompact_Icc.exists_bound_of_continuousOn J
  refine ⟨max 0 C,le_max_left _ _,fun s S=>?_⟩
  have P:abs (Real.sqrt s * abs (Real.log s))≤C:=by simpa [Real.norm_eq_abs] using H s S
  exact (le_abs_self _).trans (P.trans (le_max_right _ _))

theorem omega_subPV_norm_bound(a b:ℝ)(F:ℝ→Mat4)(x:ℝ)(X:x∈Icc a b)
    (C:ContinuousOn F (Icc a b))(M:ℝ)(M0:0≤M)
    (H:∀y∈Icc a b,‖F y-F x‖≤M*Real.sqrt |y-x|):
    ‖∫y,omegaSubPV F x y ∂cutMeasure a b‖≤M*(∫v,omegaHalfSing v ∂cutMeasure (-(b-a)) (b-a)):=by
  calc
    _≤∫y,M*omegaHalfSing (y-x) ∂cutMeasure a b:=by
      apply norm_integral_le_of_norm_le ((omega_half_fiber a b x (X.1.trans X.2)).const_mul M)
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Icc a b) measurableSet_Icc] with y Y
      exact omega_sub_holder_bound F x y M M0 (H y Y)
    _=M*(∫y,omegaHalfSing (y-x) ∂cutMeasure a b):=integral_const_mul _ _
    _≤_:=mul_le_mul_of_nonneg_left (omega_half_fiber_bound a b x X) M0

theorem omega_endpoint_log_norm_bound(a b e:ℝ)(F:ℝ→Mat4)(x:ℝ)(X:x∈Icc a b)(E:e∈Icc a b)
    (Z:F e=0)(M:ℝ)(M0:0≤M)(H:‖F x-F e‖≤M*Real.sqrt |x-e|)
    (C:ℝ)(K:∀s∈Icc (0:ℝ) (b-a),Real.sqrt s*|Real.log s|≤C):
    ‖(Real.log ((x-e)^2):ℂ) • F x‖≤2*M*C:=by
  have P:|x-e|∈Icc (0:ℝ) (b-a):=⟨abs_nonneg _,abs_le.mpr ⟨by linarith [X.1,E.2],by linarith [X.2,E.1]⟩⟩
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,Real.log_pow]
  rw [Z,sub_zero] at H
  rw [←Real.log_abs (x-e),abs_mul]
  norm_num only [Nat.cast_ofNat,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  calc
    _≤(2*abs (Real.log |x-e|))*(M*Real.sqrt |x-e|):=mul_le_mul_of_nonneg_left H (by positivity)
    _=2*M*(Real.sqrt (abs (x-e)) * abs (Real.log (abs (x-e)))):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (K _ P) (by positivity)

theorem omega_PVlog_norm_bound(a b:ℝ)(A:a≤b)(F:ℝ→Mat4)(x:ℝ)(X:x∈Icc a b)
    (Za:F a=0)(Zb:F b=0)(M:ℝ)(M0:0≤M)
    (H:∀u∈Icc a b,∀v∈Icc a b,‖F v-F u‖≤M*Real.sqrt |v-u|)
    (C:ℝ)(K:∀s∈Icc (0:ℝ) (b-a),Real.sqrt s*|Real.log s|≤C):
    ‖(Omega.PVlog a b x:ℂ) • F x‖≤2*M*C:=by
  have L:=omega_endpoint_log_norm_bound a b a F x X ⟨le_rfl,A⟩ Za M M0 (H a ⟨le_rfl,A⟩ x X) C K
  have R:=omega_endpoint_log_norm_bound a b b F x X ⟨A,le_rfl⟩ Zb M M0 (H b ⟨A,le_rfl⟩ x X) C K
  have J:(Omega.PVlog a b x:ℂ) • F x=(1/2:ℂ) •
    ((Real.log ((x-a)^2):ℂ) • F x-(Real.log ((x-b)^2):ℂ) • F x):=by
      rw [←sub_smul,smul_smul]
      unfold Omega.PVlog
      congr 1
      push_cast
      ring
  rw [J,norm_smul]
  have N:‖(1/2:ℂ)‖=1/2:=by simp [norm_div]
  rw [N]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)).trans (by linarith)

#print axioms omega_subPV_norm_bound
#print axioms omega_PVlog_norm_bound
end AdS5CFT4.Perturbative.QSC.MixedQ

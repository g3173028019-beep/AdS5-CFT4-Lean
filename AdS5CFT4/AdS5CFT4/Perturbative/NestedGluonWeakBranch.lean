import AdS5CFT4.Perturbative.NestedGluonFredholm

/-! Actual local nested thermodynamic branch with a measured
uniform bound and weak limit. The arbitrary continuation
outside the proved invertible neighborhood has no physical
meaning. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NestedGluon
open Real MeasureTheory Set Filter BES BES.Cusp AF
open scoped Topology BoundedContinuousFunction

def weakBranch(g:ℝ):B:=if H:contraction g (nestedKernel g)<1 then nestedSolve g H else nestedSource g

def weakDensity(g t:ℝ):ℝ:=zbar t*weakBranch g t

theorem weak_branch_read(g:ℝ)(H:contraction g (nestedKernel g)<1):weakBranch g=nestedSolve g H:=by simp [weakBranch,H]

theorem weak_density_cont(g:ℝ):Continuous (weakDensity g):=
  (mean_cont.inv₀ (fun t=>(mean_pos t).ne')).mul (weakBranch g).continuous

theorem weak_density_L1(g:ℝ):IntegrableOn (weakDensity g) (Ioi 0):=by
  apply Integrable.congr (thermal_L1 (weakBranch g).continuous.measurable ‖weakBranch g‖ (fun t=>by
    simpa only [Real.norm_eq_abs] using (weakBranch g).norm_coe_le_norm t))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
  unfold weakDensity
  rw [zbar_actual T]

theorem contraction_limit:Tendsto (fun g:ℝ=>contraction g (nestedKernel g)) (𝓝[>] 0) (𝓝 0):=by
  simp_rw [nested_contraction]
  have C:Continuous (fun g:ℝ=>4*g^2*effectiveCap g*moment 1):=by unfold effectiveCap;fun_prop
  simpa using (C.tendsto 0).mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)

theorem small_nested_bound:∀ᶠ g:ℝ in 𝓝[>] 0,contraction g (nestedKernel g)<1/2:=
  contraction_limit.eventually (Iio_mem_nhds (by norm_num))

theorem weak_branch_eq(g:ℝ)(H:contraction g (nestedKernel g)<1):
    weakBranch g=nestedSource g-correction g (nestedKernel g) (weakBranch g):=by
  rw [weak_branch_read g H]
  exact sourceSolve_eq g (nestedKernel g) H (nestedSource g)

theorem branch_bound:∀ᶠ g:ℝ in 𝓝[>] 0,‖weakBranch g‖≤4:=by
  filter_upwards [small_nested_bound] with g H
  have J:=weak_branch_eq g (H.trans (by norm_num))
  have A:‖weakBranch g‖≤2+contraction g (nestedKernel g)*‖weakBranch g‖:=by
    calc _=‖nestedSource g-correction g (nestedKernel g) (weakBranch g)‖:=congrArg norm J
         _≤‖nestedSource g‖+‖correction g (nestedKernel g) (weakBranch g)‖:=norm_sub_le _ _
         _≤_:=add_le_add (nestedSource_norm g) ((ContinuousLinearMap.le_opNorm _ _).trans
           (mul_le_mul_of_nonneg_right (correction_bound _ _) (norm_nonneg _)))
  nlinarith [mul_nonneg (sub_nonneg.mpr H.le) (norm_nonneg (weakBranch g))]

theorem weak_density_bound:∀ᶠ g:ℝ in 𝓝[>] 0,∀ t:ℝ,0<t→|weakDensity g t|≤4*z t:=by
  filter_upwards [branch_bound] with g H
  intro t T
  unfold weakDensity
  rw [zbar_actual T,abs_mul,abs_of_nonneg (z_pos T)]
  have A:|weakBranch g t|≤‖weakBranch g‖:=by simpa only [Real.norm_eq_abs] using (weakBranch g).norm_coe_le_norm t
  calc _≤z t*4:=mul_le_mul_of_nonneg_left (A.trans H) (z_pos T)
       _=_:=by ring

theorem weak_branch_difference(t:ℝ):
    Tendsto (fun g:ℝ=>weakBranch g t-nestedSource g t) (𝓝[>] 0) (𝓝 0):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero,Real.norm_eq_abs]
  apply squeeze_zero' (g:=fun g=>4*contraction g (nestedKernel g)) (Eventually.of_forall (fun g=>abs_nonneg _))
  · filter_upwards [small_nested_bound,branch_bound] with g H B
    have J:=weak_branch_eq g (H.trans (by norm_num))
    have D:weakBranch g-nestedSource g= -(correction g (nestedKernel g) (weakBranch g)):=by
      exact sub_eq_iff_eq_add.mpr (by simpa [sub_eq_add_neg,add_comm] using J)
    have E:|weakBranch g t-nestedSource g t|≤‖weakBranch g-nestedSource g‖:=by
      simpa only [sub_apply,Real.norm_eq_abs] using (weakBranch g-nestedSource g).norm_coe_le_norm t
    calc _≤_:=E
         _=‖correction g (nestedKernel g) (weakBranch g)‖:=by rw [D,norm_neg]
         _≤contraction g (nestedKernel g)*‖weakBranch g‖:=
           (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (correction_bound _ _) (norm_nonneg _))
         _≤_:=by rw [mul_comm 4];apply mul_le_mul_of_nonneg_left B;rw [nested_contraction];unfold effectiveCap;positivity [(moment_pos 1 (by decide)).le,fMoment_nonneg 1]
  · simpa using contraction_limit.const_mul (4:ℝ)

theorem weak_branch_limit(t:ℝ):Tendsto (fun g:ℝ=>weakBranch g t) (𝓝[>] 0) (𝓝 (nestedMean t)):=by
  have A:Continuous (fun g:ℝ=>nestedMean t*bessel0 (g*t)):=continuous_const.mul
    (continuous_bessel0.comp (continuous_id.mul continuous_const))
  have B:Tendsto (fun g:ℝ=>nestedSource g t) (𝓝[>] 0) (𝓝 (nestedMean t)):=by
    simp_rw [nestedSource_eval]
    simpa [bessel0_zero] using (A.tendsto 0).mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)
  convert (weak_branch_difference t).add B using 1
  · funext g;ring
  · ring

theorem weak_density_limit(t:ℝ)(T:0≤t):Tendsto (fun g:ℝ=>weakDensity g t) (𝓝[>] 0) (𝓝 (effectiveWeight t)):=by
  have J:=(weak_branch_limit t).const_mul (zbar t)
  rw [nested_weight t T] at J
  exact J

def weakField(g t:ℝ):ℝ:=Kact (effectiveKernel g) (weakDensity g) t

theorem actual_weak_equation:
    ∀ᶠ g:ℝ in 𝓝[>] 0,∀ t:ℝ,0≤t→weakDensity g t=effectiveWeight t*(bessel0 (g*t)-4*g^2*t*weakField g t):=by
  filter_upwards [small_nested_bound] with g H
  have J:weakDensity g=nestedDensity g (H.trans (by norm_num)):=by
    funext t
    unfold weakDensity nestedDensity
    rw [weak_branch_read g _]
  intro t T
  unfold weakField
  rw [J,actual_nested_solve _ _ _ T,effective_act_split g t (nestedDensity_L1 _ _)]
  unfold effectiveDrive
  congr 1
  ring

#print axioms weak_density_limit
#print axioms actual_weak_equation
end AdS5CFT4.Perturbative.NestedGluon

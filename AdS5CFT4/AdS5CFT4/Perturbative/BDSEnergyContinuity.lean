import AdS5CFT4.Perturbative.BDSEnergyResolvent
import AdS5CFT4.Perturbative.BDSAveragedLieb
import AdS5CFT4.Perturbative.XXXHalfFilledEnergy

/-! Actual positive physical energy per site of the undressed BDS
half-filled continuum. Uniform local integrability and the weak
coupling coefficient are obtained from its real spectral kernel
and the actual solution; not by inserting a guessed energy series. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BDSBare
open Real MeasureTheory Set Filter
open scoped Topology Interval

def scaledKernel(g u θ:ℝ):ℝ:=4*Real.sin θ^2/((u-shift g θ)^2+1/4)
def scaledEnergy(g u:ℝ):ℝ:=(2*π)⁻¹*∫θ,scaledKernel g u θ ∂circleMeasure
def siteEnergy(g:ℝ):ℝ:=∫u,bareDensity g u*bareEnergy g u
def scaledSiteEnergy(g:ℝ):ℝ:=∫u,bareDensity g u*scaledEnergy g u

theorem scaledKernel_nonneg(g u θ:ℝ):0≤scaledKernel g u θ:=by unfold scaledKernel;positivity
theorem scaledKernel_bound(g u θ:ℝ):scaledKernel g u θ≤16:=by
  unfold scaledKernel
  apply (div_le_iff₀ (by positivity)).mpr
  have A:=Real.sin_sq_le_one θ
  nlinarith [sq_nonneg (u-shift g θ)]

theorem scaledEnergy_cont:Continuous (fun z:ℝ×ℝ=>scaledEnergy z.1 z.2):=by
  unfold scaledEnergy
  apply Continuous.const_mul
  apply continuous_of_dominated (bound:=fun _:ℝ=>16)
  · intro z
    exact (show Continuous (fun θ=>scaledKernel z.1 z.2 θ) by unfold scaledKernel shift;fun_prop (disch:=intro x;positivity)).aestronglyMeasurable
  · intro z
    exact ae_of_all _ (fun θ=>by rw [Real.norm_eq_abs,abs_of_nonneg (scaledKernel_nonneg _ _ _)];exact scaledKernel_bound _ _ _)
  · exact integrable_const _
  · exact ae_of_all _ (fun θ=>by unfold scaledKernel shift;fun_prop (disch:=intro z;positivity))

theorem scaledEnergy_nonneg(g u:ℝ):0≤scaledEnergy g u:=by
  unfold scaledEnergy
  exact mul_nonneg (by positivity) (integral_nonneg (fun θ=>scaledKernel_nonneg _ _ _))

theorem scaledEnergy_bound(g u:ℝ):scaledEnergy g u≤16:=by
  have I:Integrable (scaledKernel g u) circleMeasure:=
    ((show Continuous (scaledKernel g u) by unfold scaledKernel shift;fun_prop (disch:=intro x;positivity)).intervalIntegrable _ _).1
  have H:=integral_mono_ae I (integrable_const (μ:=circleMeasure) (16:ℝ)) (ae_of_all _ (scaledKernel_bound g u))
  rw [integral_const] at H
  change _≤(circleMeasure Set.univ).toReal*16 at H
  rw [circle_mass] at H
  unfold scaledEnergy
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by simp [smul_eq_mul];field_simp)

theorem bareEnergy_scale(g u:ℝ):bareEnergy g u=g^2*scaledEnergy g u:=by
  have E:energyKernel g u=(fun θ=>g^2*scaledKernel g u θ):=by funext θ;unfold energyKernel scaledKernel;ring
  unfold bareEnergy scaledEnergy
  rw [E,integral_const_mul]
  ring

theorem density_joint_cont:Continuous (fun z:ℝ×ℝ=>bareDensity z.1 z.2):=by
  unfold bareDensity average
  apply Continuous.const_mul
  apply continuous_of_dominated (bound:=fun _:ℝ=>1/2)
  · intro z;exact (halfProfile_cont.comp (by unfold shift;fun_prop)).aestronglyMeasurable
  · intro z;exact ae_of_all _ (fun θ=>profile_bound (z.2-shift z.1 θ))
  · exact integrable_const _
  · exact ae_of_all _ (fun θ=>halfProfile_cont.comp (by unfold shift;fun_prop))

theorem siteEnergy_scale(g:ℝ):siteEnergy g=g^2*scaledSiteEnergy g:=by
  unfold siteEnergy scaledSiteEnergy
  simp_rw [bareEnergy_scale]
  rw [show (fun u=>bareDensity g u*(g^2*scaledEnergy g u))=(fun u=>g^2*(bareDensity g u*scaledEnergy g u)) by funext u;ring,integral_const_mul]

theorem shifted_profile_dom(u a:ℝ):
    halfProfile (u-a)≤exp (π*|a|)*halfProfile u:=by
  unfold halfProfile
  have A:exp (π*u)≤exp (π*|a|)*exp (π*(u-a)):=by
    rw [←exp_add]
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self a) pi_pos.le]
  have B:exp (-(π*u))≤exp (π*|a|)*exp (-(π*(u-a))):=by
    rw [←exp_add]
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le a) pi_pos.le]
  have H:cosh (π*u)≤exp (π*|a|)*cosh (π*(u-a)):=by
    rw [cosh_eq,cosh_eq]
    linarith
  apply (div_le_iff₀ (by positivity)).mpr
  rw [show exp (π*|a|)*(1/(2*cosh (π*u)))*(2*cosh (π*(u-a)))=
    exp (π*|a|)*cosh (π*(u-a))/cosh (π*u) by ring]
  apply (le_div_iff₀ (cosh_pos _)).mpr
  simpa only [one_mul] using H

theorem density_dom {g:ℝ}(G:|g|≤1)(u:ℝ):
    bareDensity g u≤exp (2*π)*halfProfile u:=by
  have A:Integrable (fun θ=>halfProfile (u-shift g θ)) circleMeasure:=
    ((halfProfile_cont.comp (by unfold shift;fun_prop)).intervalIntegrable _ _).1
  have H:=integral_mono_ae A (integrable_const (μ:=circleMeasure) (exp (2*π)*halfProfile u))
    (ae_of_all _ (fun θ=>by
      refine (shifted_profile_dom u (shift g θ)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by unfold halfProfile;positivity)
      apply exp_le_exp.mpr
      unfold shift
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))]
      have E:=mul_le_mul G (abs_cos_le_one θ) (abs_nonneg _) (by norm_num:0≤(1:ℝ))
      nlinarith [mul_le_mul_of_nonneg_left E pi_pos.le]))
  rw [integral_const] at H
  change _≤(circleMeasure Set.univ).toReal*(exp (2*π)*halfProfile u) at H
  rw [circle_mass] at H
  unfold bareDensity average
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by simp [smul_eq_mul];field_simp)

theorem scaledSite_limit:Tendsto scaledSiteEnergy (𝓝 0) (𝓝 (scaledSiteEnergy 0)):=by
  unfold scaledSiteEnergy
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun u=>16*exp (2*π)*halfProfile u)
  · exact Filter.Eventually.of_forall (fun g=>
      ((density_joint_cont.comp (continuous_const.prodMk continuous_id)).mul
        (scaledEnergy_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
  · filter_upwards [Icc_mem_nhds (by norm_num:(-1:ℝ)<0) (by norm_num:(0:ℝ)<1)] with g G
    exact ae_of_all _ (fun u=>by
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (bareDensity_nonneg g u),Real.norm_eq_abs,abs_of_nonneg (scaledEnergy_nonneg g u)]
      exact (mul_le_mul (density_dom (abs_le.mpr G) u) (scaledEnergy_bound g u)
        (scaledEnergy_nonneg _ _) (by unfold halfProfile;positivity)).trans_eq (by ring))
  · exact halfProfile_L1.const_mul _
  · exact ae_of_all _ (fun u=>
      ((density_joint_cont.comp (continuous_id.prodMk continuous_const)).mul
        (scaledEnergy_cont.comp (continuous_id.prodMk continuous_const))).continuousAt.tendsto)

theorem scaledEnergy_zero(u:ℝ):scaledEnergy 0 u=2/(u^2+1/4):=by
  have E:scaledKernel 0 u=(fun θ=>4/(u^2+1/4)*Real.sin θ^2):=by
    funext θ;unfold scaledKernel shift;simp;ring
  unfold scaledEnergy
  rw [E,integral_const_mul,←intervalIntegral.integral_of_le (by positivity:0 ≤ 2*π),integral_sin_sq]
  simp only [sin_zero,sin_two_pi,zero_mul,sub_zero,zero_sub,zero_add]
  field_simp [pi_ne_zero,show u^2+1/4≠0 by positivity]
  <;>ring

theorem scaledSite_zero:scaledSiteEnergy 0=4*Real.log 2:=by
  unfold scaledSiteEnergy
  simp_rw [bareDensity_zero,scaledEnergy_zero]
  have H:=XXX.HalfFilled.actual_root_energy
  unfold XXX.HalfFilled.rootEnergy XXX.HalfFilled.rootDensity at H
  have E:(fun x:ℝ=>((1/(2*Real.cosh (π*x)):ℝ):ℂ)/((x^2+1/4:ℝ):ℂ))=
    fun x=>((halfProfile x/(x^2+1/4):ℝ):ℂ):=by funext x;unfold halfProfile;push_cast;rfl
  rw [E,integral_complex_ofReal] at H
  have J:(∫u:ℝ,halfProfile u/(u^2+1/4))=2*Real.log 2:=by exact_mod_cast H
  rw [show (fun u:ℝ=>halfProfile u*(2/(u^2+1/4)))=fun u=>2*(halfProfile u/(u^2+1/4)) by funext u;ring,
    integral_const_mul,J]
  ring

theorem weak_bare_energy:
    Tendsto (fun g=>siteEnergy g/g^2) (𝓝[≠] 0) (𝓝 (4*Real.log 2)):=by
  have H:=scaledSite_limit.mono_left (show 𝓝[≠] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  rw [scaledSite_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with g G
  rw [siteEnergy_scale]
  field_simp [show g≠0 from G]

#print axioms weak_bare_energy
end AdS5CFT4.Perturbative.BDSBare

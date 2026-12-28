import AdS5CFT4.Perturbative.QSCCurvatureWeightJoint

/-! Actual weak endpoint of the full selected QSC curvature. The
regular weight and measured angular moment are bound separately;
the original normalized integrand then converges by domination. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Curvature
open Complex Real Set Filter MeasureTheory BES
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem actual_weight_bdd:
    ∃ C:ℝ,0≤C ∧ ∀ c:ℝ, |c|≤1→∀ p:ℝ×ℝ,p∈Icc 0 (2*π) ×ˢ Icc 0 (2*π)→‖angularWeight c p‖≤C:=by
  obtain ⟨M,H⟩:= (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=2*π) |>.prod (isCompact_Icc (a:=(0:ℝ)) (b:=2*π))) |>.exists_bound_of_continuousOn
      actual_weight_joint.continuousOn
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro c C p P
  exact (H (c,p) ⟨abs_le.mp C,P⟩).trans (le_max_left _ _)

theorem actual_anglePair_support:∀ᵐ p ∂anglePair,p∈Icc 0 (2*π) ×ˢ Icc 0 (2*π):=by
  rw [show (anglePair:Measure (ℝ×ℝ))=(volume.prod volume).restrict (Ioc 0 (2*π) ×ˢ Ioc 0 (2*π)) by exact Measure.prod_restrict _ _]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p P
  exact ⟨Ioc_subset_Icc_self P.1,Ioc_subset_Icc_self P.2⟩

def scaledIntegrand(g:ℝ)(p:ℝ×ℝ):ℂ:=angularWeight (2*π*g) p*(scaledGamma g p:ℂ)

theorem scaled_integrand_meas(g:ℝ):AEStronglyMeasurable (scaledIntegrand g) anglePair:=by
  apply Continuous.aestronglyMeasurable
  unfold scaledIntegrand scaledGamma
  exact (weight_fixed_continuous _).mul (Complex.continuous_ofReal.comp
    ((gamma_continuous.comp (continuous_const.mul chord_continuous)).div_const _))

def scaleCurve(p:ℝ×ℝ)(g:ℝ):Chart:=(2*π*g,p)
theorem scaleCurve_cont(p:ℝ×ℝ):Continuous (scaleCurve p):=
  ((continuous_const.mul continuous_id):Continuous (fun g:ℝ=>2*π*g)).prodMk continuous_const

set_option backward.isDefEq.respectTransparency true in
theorem weight_scaled_cont(p:ℝ×ℝ):Continuous (fun g:ℝ=>angularWeight (2*π*g) p):=by
  change Continuous ((fun z:Chart=>angularWeight z.1 z.2) ∘ scaleCurve p)
  exact actual_weight_joint.comp (scaleCurve_cont p)

theorem scaled_integrand_limit(p:ℝ×ℝ):
    Tendsto (fun g=>scaledIntegrand g p) (𝓝[>] (0:ℝ)) (𝓝 (angularWeight 0 p*(chord p^2*zeta 3:ℝ))) :=by
  have A:=weight_scaled_cont p
  have B:Tendsto (fun g:ℝ=>angularWeight (2*π*g) p) (𝓝[>] 0) (𝓝 (angularWeight 0 p)):=by
    simpa using A.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  exact B.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (scaled_limit p))

theorem scaled_integral_limit:
    Tendsto (fun g=>∫ p,scaledIntegrand g p ∂anglePair) (𝓝[>] (0:ℝ))
      (𝓝 (∫ p,angularWeight 0 p*(chord p^2*zeta 3:ℝ) ∂anglePair)):=by
  obtain ⟨C,C0,Cb⟩:=actual_weight_bdd
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>C*(16*zeta 3))
  · exact Eventually.of_forall scaled_integrand_meas
  · have H:∀ᶠ g:ℝ in 𝓝 (0:ℝ),2*π*g∈Ioo (-1) 1:=by
      have T:ContinuousAt (fun g:ℝ=>2*π*g) 0:=by fun_prop
      exact T.preimage_mem_nhds (by simpa using Ioo_mem_nhds (by norm_num:(-1:ℝ)<0) (by norm_num:(0:ℝ)<1))
    filter_upwards [H.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with g W G
    filter_upwards [actual_anglePair_support] with p P
    have B:|2*π*g|≤1:=abs_le.mpr ⟨W.1.le,W.2.le⟩
    have g0:0<g:=G
    unfold scaledIntegrand
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (Cb _ B p P) (gamma_scaled_bound g g0.ne' p) (abs_nonneg _) C0
  · exact integrable_const _
  · exact ae_of_all _ scaled_integrand_limit

theorem actual_scaled_curvature(g:ℝ)(G:g≠0):
    curvature g/(g:ℂ)^2=1/2*avg2 (scaledIntegrand g):=by
  unfold curvature avg2 scaledIntegrand scaledGamma
  have N:(g:ℂ)≠0:=by exact_mod_cast G
  simp_rw [Complex.ofReal_div,Complex.ofReal_pow,div_eq_mul_inv]
  have E:(fun p=>angularWeight (2*π*g) p*((regGamma (g*chord p):ℂ)*((g:ℂ)^2)⁻¹))=
    fun p=>angularWeight (2*π*g) p*(regGamma (g*chord p):ℂ)*((g:ℂ)^2)⁻¹:=by funext p;ring
  rw [E,integral_mul_const]
  ring

theorem actual_QSC_curvature_weak:
    Tendsto (fun g=>curvature g/(g:ℂ)^2) (𝓝[>] (0:ℝ)) (𝓝 (-8*(zeta 3:ℂ))):=by
  have T: Tendsto (fun g=>1/2*avg2 (scaledIntegrand g)) (𝓝[>] (0:ℝ))
      (𝓝 (1/2*avg2 (fun p=>angularWeight 0 p*(chord p^2*zeta 3:ℝ)))):=by
    unfold avg2
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul scaled_integral_limit)
  have L:1/2*avg2 (fun p=>angularWeight 0 p*(chord p^2*zeta 3:ℝ))=-8*(zeta 3:ℂ):=by
    simp_rw [Complex.ofReal_mul,Complex.ofReal_pow]
    have E:(fun p=>angularWeight 0 p*((chord p:ℂ)^2*(zeta 3:ℂ)))=
      fun p=>angularWeight 0 p*(chord p:ℂ)^2*(zeta 3:ℂ):=by funext p;ring
    rw [E]
    unfold avg2
    rw [integral_mul_const]
    have H:=actual_weak_moment
    unfold avg2 at H
    linear_combination (zeta 3:ℂ)/2*H
  rw [L] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with g G
  exact (actual_scaled_curvature g (show 0<g from G).ne').symm

#print axioms actual_QSC_curvature_weak
end AdS5CFT4.Perturbative.QSC.Curvature

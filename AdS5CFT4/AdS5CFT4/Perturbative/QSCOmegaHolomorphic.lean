import AdS5CFT4.Perturbative.QSCOmegaSpectralMeasure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Genuine complex derivative of the measured Qω
Cauchy integral off its compact positive cut. Compact
strict separation gives a uniform local integrable
inverse-square bound, hence analytic dependence on
physical spectral rapidity u off the actual translated
cut preimage. No analytic function merely postulated. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Omega
open Complex Real Set Filter Metric MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

theorem cauchy_off_open(g:ℝ):IsOpen {z:ℂ|OffCut g z}:=by
  have E:{z:ℂ|OffCut g z}=((fun y:ℝ=>(y:ℂ)) '' cutSegment g)ᶜ:=by
    ext z
    constructor
    · intro Z
      rintro ⟨y,Y,J⟩
      exact Z y Y J.symm
    · intro H y Y J
      exact H ⟨y,Y,J.symm⟩
  rw [E]
  exact ((isCompact_Icc (a:=cutLo g) (b:=cutHi g)).image Complex.continuous_ofReal).isClosed.isOpen_compl

theorem cut_separation(g:ℝ)(z:ℂ)(Z:OffCut g z):
    ∃δ:ℝ,0<δ ∧ ∀y∈cutSegment g,δ≤‖z-(y:ℂ)‖:=by
  have C:ContinuousOn (fun y:ℝ=>‖z-(y:ℂ)‖) (cutSegment g):=by fun_prop
  exact isCompact_Icc.exists_forall_le' C (fun y Y=>norm_pos_iff.mpr (sub_ne_zero.mpr (Z y Y)))

theorem cut_ball_separation(g:ℝ)(z:ℂ)(δ:ℝ)
    (D:∀y∈cutSegment g,δ≤‖z-(y:ℂ)‖)(w:ℂ)(W:w∈ball z (δ/2))
    (y:ℝ)(Y:y∈cutSegment g):δ/2≤‖w-(y:ℂ)‖:=by
  have A:‖w-z‖<δ/2:=by simpa [mem_ball,dist_eq_norm] using W
  have B:=norm_add_le (z-w) (w-(y:ℂ))
  rw [sub_add_sub_cancel,norm_sub_rev z w] at B
  linarith [D y Y]

theorem cauchy_density_jet(c y w:ℂ)(N:w-y≠0):
    HasDerivAt (fun z:ℂ=>c/(z-y)) (-c/(w-y)^2) w:=by
  have A:HasDerivAt (fun _:ℂ=>c) 0 w:=hasDerivAt_const w c
  have B:HasDerivAt (fun z:ℂ=>z-y) 1 w:=by simpa using (hasDerivAt_id w).sub_const y
  apply (A.div B N).congr_deriv
  ring

theorem cauchy_hasDerivAt(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))(z:ℂ)
    (Z:OffCut g z):
    HasDerivAt (cauchy g f) (∫y in cutSegment g,-densityInExp f y/(z-(y:ℂ))^2) z:=by
  obtain ⟨δ,D,B⟩:=cut_separation g z Z
  let μ:=volume.restrict (cutSegment g)
  let A:=fun w:ℂ=>fun y:ℝ=>densityInExp f y/(w-(y:ℂ))
  let A':=fun w:ℂ=>fun y:ℝ=> -densityInExp f y/(w-(y:ℂ))^2
  have O:∀w∈ball z (δ/2),OffCut g w:=by
    intro w W y Y
    exact sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (half_pos D) (cut_ball_separation g z δ B w W y Y)))
  have Hmeas:∀ᶠ w in 𝓝 z,AEStronglyMeasurable (A w) μ:=by
    filter_upwards [ball_mem_nhds z (half_pos D)] with w W
    exact (cauchy_integrable g G f F w (O w W)).aestronglyMeasurable
  have Hint:Integrable (A z) μ:=cauchy_integrable g G f F z Z
  have H':ContinuousOn (A' z) (cutSegment g):=
    (expDensity_continuous g G f F).neg.div
      ((continuous_const.sub Complex.continuous_ofReal).pow 2).continuousOn
      (fun y Y=>pow_ne_zero 2 (sub_ne_zero.mpr (Z y Y)))
  have Bound:∀ᵐ y ∂μ,∀w∈ball z (δ/2),‖A' w y‖≤‖densityInExp f y‖/(δ/2)^2:=by
    filter_upwards [ae_restrict_mem (s:=cutSegment g) measurableSet_Icc] with y Y w W
    unfold A'
    rw [norm_div,norm_neg,norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ (half_pos D).le (cut_ball_separation g z δ B w W y Y) 2)
  have IntB:Integrable (fun y=>‖densityInExp f y‖/(δ/2)^2) μ:=
    ((expDensity_continuous g G f F).integrableOn_Icc.norm).div_const _
  have Diff:∀ᵐ y ∂μ,∀w∈ball z (δ/2),HasDerivAt (A · y) (A' w y) w:=by
    filter_upwards [ae_restrict_mem (s:=cutSegment g) measurableSet_Icc] with y Y w W
    exact cauchy_density_jet (densityInExp f y) (y:ℂ) w (sub_ne_zero.mpr (O w W y Y))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=μ) (F:=A) (F':=A') (ball_mem_nhds z (half_pos D)) Hmeas Hint
    H'.integrableOn_Icc.aestronglyMeasurable Bound IntB Diff).2

theorem omega_domain_open(g:ℝ):IsOpen {u:ℂ|OffCut g (expCoord u)}:=
  (cauchy_off_open g).preimage (show Continuous expCoord by unfold expCoord;fun_prop)

theorem actual_omega_holomorphic(g:ℝ)(G:0<g)(f:ℝ→ℂ)(F:ContinuousOn f (rapiditySegment g))
    (u:ℂ)(Z:OffCut g (expCoord u)):DifferentiableAt ℂ (rawOmega g f) u:=by
  have A:DifferentiableAt ℂ expCoord u:=by unfold expCoord;fun_prop
  have B:DifferentiableAt ℂ (fun z=>cauchy g f (expCoord z)) u:=
    DifferentiableAt.comp (f:=expCoord) (g:=cauchy g f) u
      (cauchy_hasDerivAt g G f F _ Z).differentiableAt A
  have C:DifferentiableAt ℂ (fun z=>sourceMoment g f+I/(2*π)*cauchy g f (expCoord z)) u:=
    (differentiableAt_const _).add (B.const_mul _)
  apply C.congr_of_eventuallyEq
  filter_upwards [(omega_domain_open g).mem_nhds Z] with v V
  exact actual_omega_cauchy g G f F v V

#print axioms cauchy_hasDerivAt
#print axioms actual_omega_holomorphic
end AdS5CFT4.Perturbative.QSC.Omega

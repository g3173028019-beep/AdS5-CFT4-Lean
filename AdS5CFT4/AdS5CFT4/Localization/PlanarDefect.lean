import AdS5CFT4.Localization.DefectResponse
import AdS5CFT4.Localization.StrongCorrection

/-! # Strong asymptotic of the logarithmic defect response
No differentiation of an asymptotic expansion: the response is an actual MGF
derivative. The spectral-edge first moment relative to its mass tends to 3/2.
Identifying the circle response with the near-BPS cusp remains the 4d Ward input. -/
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace AdS5CFT4.Localization

def wignerMeasure : Measure ℝ := (volume.restrict (Ioc (-2:ℝ) 2)).withDensity
  (fun y ↦ ENNReal.ofReal (√(4-y^2)/(2*π)))

theorem wigner_integral (f : ℝ → ℝ) :
    (∫ y, f y ∂wignerMeasure) = semicircle f := by
  rw [wignerMeasure,integral_withDensity_eq_integral_toReal_smul
    (f := fun y : ℝ ↦ ENNReal.ofReal (√(4-y^2)/(2*π))) (by fun_prop) (by simp),semicircle,
    intervalIntegral.integral_of_le (by norm_num : (-2:ℝ)≤2), ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (by positivity : 0≤√(4-y^2)/(2*π))]
  simp only [smul_eq_mul]; ring

private theorem wigner_exp_all :
    integrableExpSet (fun y : ℝ ↦ y/2) wignerMeasure = univ := by
  ext t
  simp only [integrableExpSet,Set.mem_ofPred_eq,Set.mem_univ,iff_true,wignerMeasure]
  rw [integrable_withDensity_iff_integrable_smul₀'
    (f := fun y : ℝ ↦ ENNReal.ofReal (√(4-y^2)/(2*π))) (by fun_prop) (by simp)]
  have H (y : ℝ) : (ENNReal.ofReal (√(4-y^2)/(2*π))).toReal • exp (t*(y/2)) =
      √(4-y^2)/(2*π)*exp (t*(y/2)) := by rw [ENNReal.toReal_ofReal (by positivity)]; rfl
  simp_rw [H]
  change IntegrableOn (fun y : ℝ ↦ √(4-y^2)/(2*π)*exp (t*(y/2))) (Ioc (-2:ℝ) 2)
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-2:ℝ)≤2)]
  apply Continuous.intervalIntegrable
  fun_prop

/-- Direct planar-circle function in L=√λ and its measured derivative insertion. -/
def planarL (L : ℝ) := semicircle (fun y ↦ exp ((L/2)*y))
def planarDerivative (L : ℝ) := semicircle (fun y ↦ (y/2)*exp ((L/2)*y))

private theorem planarL_mgf :
    planarL = mgf (fun y : ℝ ↦ y/2) wignerMeasure := by
  ext L
  simp only [planarL,mgf,wigner_integral]
  congr 1
  funext y; congr 1; ring

theorem planarL_pos (L : ℝ) : 0 < planarL L := by
  rw [planarL_mgf]
  apply mgf_pos'
  · intro h
    have hw := wigner_integral (fun _ ↦ (1:ℝ))
    simp [h,semicircle_mass] at hw
  · change L ∈ integrableExpSet (fun y : ℝ ↦ y/2) wignerMeasure
    simp [wigner_exp_all]

theorem planarL_deriv (L : ℝ) : HasDerivAt planarL (planarDerivative L) L := by
  have h := hasDerivAt_mgf (μ := wignerMeasure) (X := fun y : ℝ ↦ y/2) (t := L)
    (by simp [wigner_exp_all])
  rw [←planarL_mgf,wigner_integral] at h
  simpa only [planarDerivative,show (fun y : ℝ ↦ y/2*exp (L*(y/2))) =
      fun y ↦ y/2*exp ((L/2)*y) from funext (fun y ↦ by rw [show L*(y/2)=(L/2)*y by ring])] using h

private theorem deficit (L : ℝ) :
    semicircle (fun y ↦ exp (L/2*y)*(L*(1-y/2))) = L*(planarL L-planarDerivative L) := by
  unfold planarL planarDerivative semicircle
  have hm (y : ℝ) : √(4-y^2)*(exp (L/2*y)*(L*(1-y/2))) =
      L*(√(4-y^2)*exp (L/2*y) - √(4-y^2)*(y/2*exp (L/2*y))) := by ring
  simp_rw [hm]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub]
  · ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

private theorem edgeFirst_limit :
    Tendsto (fun L : ℝ ↦ ∫ v in Ioi (0:ℝ), edge L v*v) atTop (𝓝 (√2 * (3*√π/4))) := by
  have H := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0:ℝ))) (l := (atTop : Filter ℝ))
    (F := fun L v ↦ edge L v*v) (f := fun v ↦ √2*edgeRadialWeight v)
    (fun v ↦ √2*edgeRadialWeight v) (Filter.Eventually.of_forall (fun _ ↦ by fun_prop [edge]))
    ?_ (edgeRadialWeight_int.const_mul _) ?_
  · rwa [integral_const_mul,edgeRadialWeight_value] at H
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    rw [norm_mul, Real.norm_eq_abs v, abs_of_nonneg (le_of_lt hv)]
    convert mul_le_mul_of_nonneg_right (edge_norm_le hL (le_of_lt hv)) (le_of_lt hv) using 1
    dsimp [edgeRadialWeight];ring
  · apply Filter.Eventually.of_forall; intro v
    have h : Tendsto (fun L : ℝ ↦ v/L) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul v
    have H := (((tendsto_const_nhds (x := (2:ℝ))).sub h).sqrt.const_mul (exp (-v)*√v)).mul_const v
    simpa only [edge,edgeRadialWeight,sub_zero,mul_assoc,mul_left_comm,mul_comm] using H

theorem planar_log_derivative_deficit :
    Tendsto (fun L : ℝ ↦ L*(1-deriv (fun l ↦ log (planarL l)) L)) atTop (𝓝 (3/2)) := by
  have H := edgeFirst_limit.div edge_limit (by positivity)
  have hc : √2*(3*√π/4)/(√2*(√π/2))=(3/2:ℝ) := by field_simp (disch := positivity); ring
  rw [hc] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  have hu := edge_change_variables L hL
  have hm := edge_test_change (fun v ↦ v) L hL
  rw [deficit] at hm
  change L*√L*exp (-L)*planarL L = _ at hu
  rw [((planarL_deriv L).log (planarL_pos L).ne').deriv]
  have hpi : (2/π:ℝ) ≠ 0 := by positivity
  change (∫ v in Ioi (0:ℝ), edge L v*v)/(∫ v in Ioi (0:ℝ),edge L v) =
    L*(1 - planarDerivative L/planarL L)
  rw [←mul_div_mul_left (∫ v in Ioi (0:ℝ), edge L v*v) (∫ v in Ioi (0:ℝ),edge L v) hpi,
      ←hm, ←hu, mul_div_mul_left _ _ (by positivity : L*√L*exp (-L) ≠ 0)]
  field_simp [(planarL_pos L).ne']
  <;> ring

theorem planar_response_strong :
    Tendsto (fun lam : ℝ ↦ circleResponse (fun l ↦ besselRatio (l/4)) lam - √lam/(4*π^2))
      atTop (𝓝 (-3/(8*π^2))) := by
  have H := (planar_log_derivative_deficit.comp Real.tendsto_sqrt_atTop).const_mul (-1/(4*π^2))
  have hc : -1/(4*π^2)*(3/2) = -3/(8*π^2) := by ring
  rw [hc] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hl
  have he : (fun l : ℝ ↦ log (besselRatio (l/4))) =ᶠ[𝓝 lam]
      ((fun L ↦ log (planarL L)) ∘ Real.sqrt) := by
    filter_upwards [lt_mem_nhds hl] with l h
    simp only [Function.comp_apply,planarL,semicircle_laplace]
    rw [div_pow,Real.sq_sqrt h.le];norm_num
  have hg := ((planarL_deriv √lam).log (planarL_pos √lam).ne')
  rw [circleResponse,he.deriv_eq,(hg.comp lam (Real.hasDerivAt_sqrt hl.ne')).deriv,Function.comp_apply,hg.deriv]
  have hL := Real.sq_sqrt hl.le
  have hp := (planarL_pos √lam).ne'
  field_simp (disch := first | exact hp | positivity)
  <;> nlinarith only [hL,congrArg (fun x : ℝ ↦ x*planarDerivative √lam) hL]

#print axioms planar_response_strong
end AdS5CFT4.Localization

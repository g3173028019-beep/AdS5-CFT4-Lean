import AdS5CFT4.Perturbative.DoubleBoxUVSevenRiesz
/-! The remaining momentum is integrated over the actual radial
seven-dimensional shell 1<|q|≤R, after absolutely convergent
integration of the other momentum. This is an explicit IR-safe
UV-cutoff scheme, not an evaluation of a scaleless vacuum graph.
The true product-measure integrability and normalized logarithms
are verified for both original propagator multiplicities. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleBoxUV
open Real MeasureTheory Set Metric
open AdS5CFT4.Protected.Witten.Contact (positive_fubini)

theorem dim7:Module.finrank ℝ E7=7:=by simp [E7,AdS5CFT4.Protected.Witten.E]
theorem ball7_real:(volume:Measure E7).real (ball 0 1)=16*π^3/105:=by
  unfold Measure.real
  rw [InnerProductSpace.volume_ball_of_dim_odd (k:=3) (by rw [dim7])]
  norm_num [dim7,Nat.doubleFactorial,ENNReal.toReal_ofReal (by positivity : 0≤π^3*16/105)]
  ring

def shellSet (R:ℝ):Set E7 := {q|‖q‖∈Ioc (1:ℝ) R}
def shellMeasure (R:ℝ):Measure E7:=volume.restrict (shellSet R)
theorem shell_meas (R:ℝ):MeasurableSet (shellSet R):=measurable_norm measurableSet_Ioc

def shellKernel(R r:ℝ):ℝ:=(Ioc (1:ℝ) R).indicator (fun y=> (y^7)⁻¹) r

theorem actual_shell {R:ℝ}(H:1≤R):
    (∫q:E7,shellKernel R ‖q‖)=16*π^3/15*log R:=by
  rw [integral_fun_norm_addHaar (volume:Measure E7),dim7,ball7_real]
  have E(r:ℝ):r^(7-1:ℕ) • shellKernel R r=(Ioc (1:ℝ) R).indicator (fun y=>y⁻¹) r:=by
    by_cases h:r∈Ioc (1:ℝ) R
    · simp only [shellKernel,indicator_of_mem h,smul_eq_mul]
      norm_num
      field_simp [show r≠0 by linarith [h.1]]
    · simp [shellKernel,indicator_of_notMem h]
  simp_rw [E]
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset
    (show Ioc (1:ℝ) R⊆Ioi 0 from fun y hy=>lt_trans zero_lt_one hy.1),
    ←intervalIntegral.integral_of_le H,integral_inv_of_pos zero_lt_one (lt_of_lt_of_le zero_lt_one H)]
  norm_num [smul_eq_mul]
  ring

theorem restricted_shell {R:ℝ}(H:1≤R):
    (∫ q:E7,(‖q‖^7)⁻¹ ∂shellMeasure R)=16*π^3/15*log R:=by
  unfold shellMeasure
  rw [←integral_indicator (shell_meas R)]
  exact actual_shell H

def uvIntegrand(a b:ℕ)(q p:E7):ℝ:=(‖q‖^6)⁻¹*innerEdges a b p q

-- The actual seven bare denominator factors after deleting external
-- momenta: three lines of the two-loop vacuum graph with multiplicities
-- (3,3,1) or (2,3,2), matching the original graph topologies.
theorem planar_literal_edges(q p:E7):
    uvIntegrand 3 1 q p=
      (‖p‖^2*‖p‖^2*‖p‖^2*‖q‖^2*‖q‖^2*‖q‖^2*‖p+q‖^2)⁻¹:=by
  unfold uvIntegrand innerEdges
  rw [←mul_inv,←mul_inv]
  congr 1
  ring
theorem crossed_literal_edges(q p:E7):
    uvIntegrand 2 2 q p=
      (‖p‖^2*‖p‖^2*‖q‖^2*‖q‖^2*‖q‖^2*‖p+q‖^2*‖p+q‖^2)⁻¹:=by
  unfold uvIntegrand innerEdges
  rw [←mul_inv,←mul_inv]
  congr 1
  ring

theorem outer_density(a b:ℕ)(c:ℝ)
    (h:∀q:E7,q≠0→(∫p:E7,innerEdges a b p q)=c/‖q‖)(q:E7)(hq:q≠0):
    (∫p:E7,uvIntegrand a b q p)=c*(‖q‖^7)⁻¹:=by
  unfold uvIntegrand
  rw [integral_const_mul,h q hq]
  have Z:‖q‖≠0:=norm_ne_zero_iff.mpr hq
  field_simp [Z]

def rawLoop(a b:ℕ)(R:ℝ):ℝ:=∫q:E7,(∫p:E7,uvIntegrand a b q p) ∂shellMeasure R

theorem actual_raw(a b:ℕ)(c:ℝ)
    (h:∀q:E7,q≠0→(∫p:E7,innerEdges a b p q)=c/‖q‖){R:ℝ}(H:1≤R):
    rawLoop a b R=c*(16*π^3/15*log R):=by
  unfold rawLoop
  have E:(fun q:E7=>∫p:E7,uvIntegrand a b q p)=ᵐ[shellMeasure R]
      fun q=>c*(‖q‖^7)⁻¹:=by
    filter_upwards [ae_restrict_mem (shell_meas R)] with q hq
    apply outer_density a b c h q
    intro Z
    have L:1<‖q‖:=hq.1
    norm_num [Z] at L
  rw [integral_congr_ae E,integral_const_mul,restricted_shell H]

theorem actual_joint_integrable(a b:ℕ){c R:ℝ}(hc:0<c)(H:1<R)
    (h:∀q:E7,q≠0→(∫p:E7,innerEdges a b p q)=c/‖q‖):
    Integrable (Function.uncurry (uvIntegrand a b)) ((shellMeasure R).prod volume):=by
  apply positive_fubini
  · unfold Function.uncurry uvIntegrand innerEdges
    fun_prop
  · exact ae_of_all _ (fun q=>ae_of_all _ (fun p=>by unfold uvIntegrand innerEdges;positivity))
  · filter_upwards [ae_restrict_mem (shell_meas R)] with q hq
    have N:0<‖q‖:=zero_lt_one.trans hq.1
    rw [outer_density a b c h q (norm_pos_iff.mp N)]
    positivity
  · change 0<rawLoop a b R
    rw [actual_raw a b c h H.le]
    exact mul_pos hc (mul_pos (by positivity) (log_pos H))

def normalized(a b:ℕ)(R:ℝ):ℝ := rawLoop a b R/(2*π)^14

theorem actual_planar_log {R:ℝ}(H:1≤R):
    normalized 3 1 R=π/(5*(4*π)^7)*log R:=by
  unfold normalized
  rw [actual_raw 3 1 (3*π^5/16) (by
    intro q hq;rw [actual_planar_inner q hq];ring) H]
  field_simp [pi_ne_zero]
  ring

theorem actual_crossed_log {R:ℝ}(H:1≤R):
    normalized 2 2 R=2*π/(15*(4*π)^7)*log R:=by
  unfold normalized
  rw [actual_raw 2 2 (π^5/8) (by
    intro q hq;rw [actual_crossed_inner q hq];ring) H]
  field_simp [pi_ne_zero]
  ring

end AdS5CFT4.Perturbative.DoubleBoxUV
#print axioms AdS5CFT4.Perturbative.DoubleBoxUV.actual_joint_integrable
#print axioms AdS5CFT4.Perturbative.DoubleBoxUV.actual_planar_log
#print axioms AdS5CFT4.Perturbative.DoubleBoxUV.actual_crossed_log

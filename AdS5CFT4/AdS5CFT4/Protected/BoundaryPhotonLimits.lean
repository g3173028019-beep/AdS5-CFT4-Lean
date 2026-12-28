import AdS5CFT4.Protected.BoundaryPhotonSchwinger

/-! True normalization and decay of the Schwinger Maxwell
mode. UV value one and IR vanishing are actual measured limits,
not arbitrary boundary conditions selected to fit a beta function. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryPhoton
open Real MeasureTheory Set Filter
open scoped Topology
lemma moment0_zero:moment 0 0=1:=by
  unfold moment density
  simp only [zero_div,sub_zero,pow_zero,div_one]
  exact integral_exp_neg_Ioi_zero
lemma density0_bound{a s:ℝ}(ha:0≤a)(hs:0<s):‖density 0 a s‖≤exp (-s):=by
  rw [Real.norm_eq_abs,abs_of_nonneg (density_nonneg 0 a hs)]
  unfold density;simp only [pow_zero,div_one]
  exact Real.exp_le_exp.mpr (by linarith [div_nonneg ha hs.le])
theorem actual_moment0_UV:Tendsto (moment 0) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  rw [←moment0_zero]
  unfold moment
  apply tendsto_integral_filter_of_dominated_convergence (fun s:ℝ=>exp (-s))
  · exact Eventually.of_forall fun a=>(density_meas 0 a).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with a ha
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    exact density0_bound ha.le hs
  · exact integrableOn_exp_neg_Ioi 0
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    have H:0<s:=hs
    have C:Continuous (fun a:ℝ=>density 0 a s):=by unfold density;simp only [pow_zero,div_one];fun_prop
    exact C.continuousAt.continuousWithinAt.tendsto

theorem actual_moment_IR(m:ℕ):Tendsto (moment m) atTop (𝓝 0):=by
  have H:(∫s:ℝ,(0:ℝ) ∂ray)=0:=by simp
  rw [←H];unfold moment
  apply tendsto_integral_filter_of_dominated_convergence (fun s:ℝ=>major m 1*exp (-s))
  · exact Eventually.of_forall fun a=>(density_meas m a).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with a ha
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    exact density_bound m zero_lt_one ha hs
  · exact (integrableOn_exp_neg_Ioi 0).const_mul _
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    have Hs:0<s:=hs
    have J:Tendsto (fun a:ℝ=>a/s) atTop atTop:=tendsto_id.atTop_div_const Hs
    have K:Tendsto (fun a:ℝ=> -s-a/s) atTop atBot:=tendsto_atBot_add_const_left _ (-s) (tendsto_neg_atTop_atBot.comp J)
    have U:=tendsto_exp_atBot.comp K
    simpa [density] using U.div_const (s^m)
#print axioms actual_moment0_UV
#print axioms actual_moment_IR
end AdS5CFT4.Protected.BoundaryPhoton

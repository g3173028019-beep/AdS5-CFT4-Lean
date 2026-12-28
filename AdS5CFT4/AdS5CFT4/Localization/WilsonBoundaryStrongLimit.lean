import AdS5CFT4.Localization.WilsonBoundaryStrongDominant
/-! Actual moving-domain dominated convergence for the original
boundary dressing near the mirror pole. This proves the logarithmic
constant as the measured convergent integral before any Binet
Gamma evaluation is imported. -/
noncomputable section
open Real Complex Set MeasureTheory Filter
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

def strongConstant(a:ℝ):ℝ:=∫v in Ioi (0:ℝ),limitCore a v

lemma scaled_meas(g:ℝ){a:ℝ}(A:0<a):Measurable (scaledRem g a):=by
  apply Measurable.indicator _ measurableSet_Ioc
  have C:Continuous (arg g):=by unfold arg;fun_prop
  unfold scaledCore
  exact ((continuous_const.div ((C.pow 2).add continuous_const)
    (fun v=>(show 0<arg g v^2+(2*π*a)^2 by positivity).ne')).mul
    (remLog_cont.comp C)).measurable

theorem rem_limit{a:ℝ}(A:0<a):
    Tendsto (fun g:ℝ=>rem g a) atTop (𝓝 (strongConstant a)):=by
  have H:Tendsto (fun g:ℝ=>∫v in Ioi (0:ℝ),scaledRem g a v) atTop (𝓝 (strongConstant a)):=by
    unfold strongConstant
    apply tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi 0)) (bound:=dominant a)
    · exact Eventually.of_forall (fun g=>(scaled_meas g A).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (a/4)] with g G
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v V
      exact scaled_bound (lt_of_lt_of_le (by positivity) G) A G V
    · exact (dom_integrable a).integrableOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v V
      exact scaled_point A V
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
  exact (rem_scaled G A).symm

theorem log_source_strong(a:ℕ)(A:0<a):
    Tendsto (fun g:ℝ=>Real.log (signedF g a)-2*(a:ℝ)*Real.log (8*g/a)) atTop
      (𝓝 (strongConstant a)):=by
  have A':0<(a:ℝ):=by exact_mod_cast A
  have H:=(first_remainder A').add (rem_limit A')
  rw [zero_add] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
  rw [exact_split G a A]
  ring

theorem source_power_strong(a:ℕ)(A:0<a):
    Tendsto (fun g:ℝ=>signedF g a/(8*g/a)^(2*a)) atTop
      (𝓝 (Real.exp (strongConstant a))) :=by
  have H:=Real.continuous_exp.continuousAt.tendsto.comp (log_source_strong a A)
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with g G
  have A':0<(a:ℝ):=by exact_mod_cast A
  have S:0<signedF g a:=by unfold signedF commonF relativeF;positivity
  have R:0<8*g/(a:ℝ):=by positivity
  change Real.exp (Real.log (signedF g a)-2*(a:ℝ)*Real.log (8*g/a))=_
  rw [Real.exp_sub,Real.exp_log S,show 2*(a:ℝ)=((2*a:ℕ):ℝ) by push_cast;rfl,
    ←Real.log_pow,Real.exp_log (pow_pos R _)]

#print axioms rem_limit
#print axioms source_power_strong
end AdS5CFT4.Localization.BoundaryDressing

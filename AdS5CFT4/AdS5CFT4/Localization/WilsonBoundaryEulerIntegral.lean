import AdS5CFT4.Localization.WilsonBoundaryEulerMarginal
/-! Integrate the nonnegative Euler-cell differences against the
true Cauchy measure. Their monotone pointwise limit is dominated
by the actual previously measured boundary-layer remainder. -/
noncomputable section
open Real Complex Set MeasureTheory Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

lemma limitCore_int{a:ℝ}(A:0<a):IntegrableOn (limitCore a) (Ioi 0):=by
  refine (dom_integrable a).integrableOn.mono' ?_ ?_
  · unfold limitCore
    exact ((by fun_prop : Measurable (fun v:ℝ=>4*a/(v^2+(2*π*a)^2))).mul remLog_cont.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v V
    have H:=tendsto_norm.comp (scaled_point A V)
    apply le_of_tendsto H
    filter_upwards [eventually_ge_atTop (a/4)] with g G
    exact scaled_bound (lt_of_lt_of_le (by positivity) G) A G V

lemma limitCore_scale(a q:ℝ):
    2*π*limitCore a (2*π*q)=remLog (2*π*q)*cauchyWeight a q:=by
  unfold limitCore cauchyWeight
  rw [show (2*π*q)^2+(2*π*a)^2=(2*π)^2*(q^2+a^2) by ring]
  by_cases Q:q^2+a^2=0
  · simp [Q]
  · field_simp [Real.pi_ne_zero,Q]
    ring

lemma remainder_int{a:ℝ}(A:0<a):
    IntegrableOn (fun q=>remLog (2*π*q)*cauchyWeight a q) (Ioi 0):=by
  have H:=integrableOn_Ioi_comp_mul_left_iff (limitCore a) 0 (by positivity:0<2*π)
  rw [mul_zero] at H
  have J:=((H.mpr (limitCore_int A)).const_mul (2*π))
  apply J.congr
  exact ae_of_all _ (fun q=>limitCore_scale a q)
lemma strongConstant_read(a:ℝ):
    strongConstant a=∫q in Ioi (0:ℝ),remLog (2*π*q)*cauchyWeight a q:=by
  unfold strongConstant
  simp_rw [←limitCore_scale,integral_const_mul]
  have H:=integral_comp_mul_left_Ioi' (limitCore a) 0 (by positivity:0<2*π)
  simpa [smul_eq_mul] using H.symm

lemma cellGap_bound{q:ℝ}(Q:0<q)(N:ℕ):cellGap q N≤ -remLog (2*π*q):=by
  apply ge_of_tendsto (cellGap_limit Q)
  filter_upwards [eventually_ge_atTop N] with M H
  exact cellGap_mono Q H

lemma cellGap_meas(N:ℕ):Measurable (fun q=>cellGap q N):=by
  unfold cellGap
  simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
  have K:Measurable (fun p:ℝ×ℝ=>poleLog p.1 p.2):=by unfold poleLog;fun_prop
  have J:=K.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (0:ℝ) N))
  apply J.measurable.sub
  unfold cellSum poleLog
  fun_prop

theorem gapAverage_limit{a:ℝ}(A:0<a):
    Tendsto (gapAverage a) atTop (𝓝 (-strongConstant a)):=by
  rw [strongConstant_read,←integral_neg]
  unfold gapAverage
  apply tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi 0)) (bound:=fun q=> -remLog (2*π*q)*cauchyWeight a q)
  · exact Eventually.of_forall (fun N=>((cellGap_meas N).mul (by unfold cauchyWeight;fun_prop)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun N=>by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with q Q
      rw [Real.norm_of_nonneg (mul_nonneg (cellGap_nonneg Q N) (cauchyWeight_nonneg A q))]
      exact mul_le_mul_of_nonneg_right (cellGap_bound Q N) (cauchyWeight_nonneg A q))
  · have H:IntegrableOn (fun q=> -(remLog (2*π*q)*cauchyWeight a q)) (Ioi 0):=(remainder_int A).neg
    change IntegrableOn (fun q=> -remLog (2*π*q)*cauchyWeight a q) (Ioi 0)
    simpa only [neg_mul] using H
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with q Q
    have H:=(cellGap_limit Q).mul_const (cauchyWeight a q)
    simpa [neg_mul] using H

#print axioms gapAverage_limit
end AdS5CFT4.Localization.BoundaryDressing

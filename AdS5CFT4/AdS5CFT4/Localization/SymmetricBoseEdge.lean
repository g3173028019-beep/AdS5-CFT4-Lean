import AdS5CFT4.Localization.BoseRealMoment
/-! Actual semicircle continuum Bose occupation (not an annealed finite-rank
fugacity function). The energy is the gap x=2−X from the upper edge of the
normalized semicircle on [-2,2], and a≥0 is a positive chemical-potential
gap. The square root is zero on x≥4, including the moving truncation. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.SymmetricBose
def edge (x:ℝ):ℝ:=sqrt (x*(4-x))/(2*π)
def fillKernel (u a x:ℝ):ℝ:=edge x/(exp (u*x+a)-1)
def filling (u a:ℝ):ℝ:=∫x in Ioi 0,fillKernel u a x
def period (x:ℝ):ℝ:=sqrt x/(exp x-1)
def scaled (u a y:ℝ):ℝ:=sqrt (1-y/(4*u))*sqrt y/(exp (y+a)-1)/π
theorem period_i:IntegrableOn period (Ioi 0):=by
  have H:=BoseMoment.L1 (a:=3/2) (by norm_num)
  refine H.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
  unfold BoseMoment.bose period
  rw [show (3/2-1:ℝ)=1/2 by ring,sqrt_eq_rpow]
theorem scaled_bound {u a x:ℝ}(U:0<u)(A:0≤a)(X:0<x):
    ‖scaled u a x‖≤period x/π:=by
  have T:0<exp x-1:=sub_pos.mpr (one_lt_exp_iff.mpr X)
  have J:exp x-1≤exp (x+a)-1:=sub_le_sub_right (exp_le_exp.mpr (by linarith)) _
  have P:sqrt (1-x/(4*u))≤1:=by
    have H:sqrt (1-x/(4*u))≤ sqrt 1:=sqrt_le_sqrt (by linarith [div_nonneg X.le (show 0≤4*u by positivity)])
    simpa using H
  unfold scaled period
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity [T.trans_le J])]
  exact div_le_div_of_nonneg_right
    ((div_le_div_iff_of_pos_right (T.trans_le J)).2 (by nlinarith only [mul_le_mul_of_nonneg_right P (sqrt_nonneg x)] ) |>.trans
      (div_le_div_of_nonneg_left (sqrt_nonneg _) T J)) pi_pos.le
theorem scaled_i {u a:ℝ}(U:0<u)(A:0≤a):IntegrableOn (scaled u a) (Ioi 0):=by
  apply (period_i.div_const π).mono'
  · apply Measurable.aestronglyMeasurable
    unfold scaled;fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    exact scaled_bound U A X
theorem edge_factor {x:ℝ}(X:0<x):
    edge x=sqrt (1-x/4)*sqrt x/π:=by
  unfold edge
  rw [sqrt_mul X.le,show 4-x=4*(1-x/4) by ring,sqrt_mul (by norm_num:0≤(4:ℝ))]
  norm_num
  ring
theorem dilation_point {u:ℝ}(U:0<u)(a:ℝ){x:ℝ}(X:0<x):
    scaled u a (u*x)=sqrt u*fillKernel u a x:=by
  unfold scaled fillKernel
  rw [edge_factor X,sqrt_mul U.le,show u*x/(4*u)=x/4 by field_simp]
  ring
theorem dilation {u:ℝ}(U:0<u)(a:ℝ):
    u*sqrt u*filling u a=∫y in Ioi 0,scaled u a y:=by
  have H:=integral_comp_mul_left_Ioi (scaled u a) 0 U
  change (∫x in Ioi 0,scaled u a (u*x))=u⁻¹ • (∫y in Ioi (u*0),scaled u a y) at H
  simp only [mul_zero,smul_eq_mul] at H
  have J:(∫x in Ioi 0,scaled u a (u*x))=sqrt u*filling u a:=by
    unfold filling;rw [←integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x X↦dilation_point U a X)
  rw [J] at H
  rw [mul_assoc,H,←mul_assoc,mul_inv_cancel₀ U.ne',one_mul]
theorem strong_critical:
    Tendsto (fun u:ℝ↦u*sqrt u*filling u 0) atTop (𝓝 (sqrt π/2*BoseMoment.zeta (3/2)/π)):=by
  have L:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ))) (l:=atTop)
    (F:=fun u:ℝ↦scaled u 0) (f:=fun x:ℝ↦period x/π) (fun x↦period x/π)
    (Eventually.of_forall (fun u↦by apply Measurable.aestronglyMeasurable;unfold scaled;fun_prop))
    ?_ (period_i.div_const π) ?_
  · have H:(∫x in Ioi 0,period x/π)=sqrt π/2*BoseMoment.zeta (3/2)/π:=by
      unfold period;rw [integral_div,BoseMoment.half_eval]
    rw [H] at L
    apply L.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u U
    exact (dilation U 0).symm
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u U
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    exact scaled_bound U (le_refl 0) X
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    have R:Tendsto (fun u:ℝ↦x/(4*u)) atTop (𝓝 0):=by
      have Q:Tendsto (fun u:ℝ↦u⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
      simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using Q.const_mul (x/4)
    have H:=Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=(1:ℝ))).sub R)
    have J:Tendsto (fun u:ℝ↦sqrt (1-x/(4*u))) atTop (𝓝 1):=by simpa [Function.comp_def] using H
    unfold scaled period
    simpa [add_zero] using ((J.mul_const (sqrt x)).div_const (exp x-1)).div_const π
#print axioms dilation
#print axioms strong_critical
end AdS5CFT4.Localization.SymmetricBose

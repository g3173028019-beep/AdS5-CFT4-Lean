import AdS5CFT4.Localization.WilsonOrdinaryBesselNorm
/-! The genuinely moving strong-coupling localization integral
of arXiv:2405.10862 Eq.(5.6), s=√λ. Keep the full χ(2πx/s)
factor. The first positive term converges by its true J1²/x
integrable majorant. The signed second term must instead use
the moving x=su chart: it decays by actual Bessel oscillation
and the integrable Cauchy weight. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.WilsonIntegratedLocalStrong
open WilsonOrdinaryBessel

def chiHalf(u:ℝ):ℝ:=(u/sinh u)^2
lemma chi_bound{u:ℝ}(U:0<u):0≤chiHalf u ∧ chiHalf u≤1:=by
  have H:=sinh_pos_iff.mpr U
  have A:0≤u/sinh u:=div_nonneg U.le H.le
  exact ⟨sq_nonneg _,pow_le_one₀ A ((div_le_one H).mpr (self_le_sinh_iff.mpr U.le))⟩
lemma chi_limit:Tendsto chiHalf (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have D:HasDerivAt sinh 1 0:=by simpa using hasDerivAt_sinh 0
  have H:Tendsto (fun u:ℝ↦sinh u/u) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa only [zero_add,add_zero,sinh_zero,sub_zero,smul_eq_mul,inv_mul_eq_div] using D.tendsto_slope_zero_right
  have T:=(H.inv₀ one_ne_zero).pow 2
  simp only [inv_one,one_pow] at T
  apply T.congr'
  filter_upwards with u
  unfold chiHalf
  rw [inv_div]
lemma smallArgument_top{x:ℝ}(X:0<x):Tendsto (fun s:ℝ↦π*x/s) atTop (𝓝[>] (0:ℝ)):=by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (π*x)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s S
    exact div_pos (mul_pos pi_pos X) S
lemma scaledDen_top(x:ℝ):Tendsto (fun s:ℝ↦s^2/(x^2+s^2)) atTop (𝓝 1):=by
  have D:Tendsto (fun s:ℝ↦x/s) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul x
  have H:=((D.pow 2).const_add 1).inv₀ (by norm_num : 1+(0:ℝ)^2≠0)
  norm_num at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s S
  change (1+(x/s)^2)⁻¹=s^2/(x^2+s^2)
  field_simp [S.ne',show x^2+s^2≠0 by positivity]
  <;>ring

def first(s x:ℝ):ℝ:=chiHalf (π*x/s)*(s^2/(x^2+s^2))*normDensity x
def second(s x:ℝ):ℝ:=chiHalf (π*x/s)*(s/(x^2+s^2))*J0 x*J1 x
def secondScaled(s u:ℝ):ℝ:=chiHalf (π*u)/(1+u^2)*J0 (s*u)*J1 (s*u)
lemma first_nonneg_bound{s x:ℝ}(S:0<s)(X:0<x):0≤first s x ∧ first s x≤normDensity x:=by
  have C:=chi_bound (show 0<π*x/s by positivity)
  have P:0 ≤ s^2/(x^2+s^2):=by positivity
  have Q:s^2/(x^2+s^2)≤1:=(div_le_one (by positivity)).mpr (by linarith [sq_nonneg x])
  have N:0≤normDensity x:=div_nonneg (sq_nonneg _) X.le
  unfold first
  exact ⟨mul_nonneg (mul_nonneg C.1 P) N,
    by simpa using mul_le_mul_of_nonneg_right (mul_le_one₀ C.2 P Q) N⟩
lemma J0_meas:Measurable J0:=(continuous_iff_continuousAt.mpr (fun x↦(J0_jet x).continuousAt)).measurable
lemma J1_meas:Measurable J1:=(continuous_iff_continuousAt.mpr (fun x↦(J1_jet x).continuousAt)).measurable
lemma norm_meas:Measurable normDensity:=by unfold normDensity;exact (J1_meas.pow_const 2).div measurable_id
lemma first_meas(s:ℝ):Measurable (first s):=by
  have M:Measurable (fun x:ℝ↦π*x/s):=(measurable_const.mul measurable_id).div_const _
  have C:Measurable chiHalf:=(measurable_id.div Real.measurable_sinh).pow_const 2
  have D:Measurable (fun x:ℝ↦s^2/(x^2+s^2)):=measurable_const.div ((measurable_id.pow_const 2).add measurable_const)
  exact ((C.comp M).mul D).mul norm_meas
lemma first_integrable{s:ℝ}(S:0<s):IntegrableOn (first s) (Ioi (0:ℝ)):=by
  refine norm_L1.mono' (first_meas s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x X
  have E:=first_nonneg_bound S X
  rw [Real.norm_eq_abs,abs_of_nonneg E.1]
  exact E.2
theorem first_limit:Tendsto (fun s:ℝ↦∫x in Ioi (0:ℝ),first s x) atTop (𝓝 (1/2)):=by
  rw [←genuine_norm]
  apply tendsto_integral_filter_of_dominated_convergence normDensity
  · exact Eventually.of_forall fun s↦(first_meas s).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with s S
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x X
    have H:=first_nonneg_bound S X
    rw [Real.norm_eq_abs,abs_of_nonneg H.1]
    exact H.2
  · exact norm_L1
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x X
    have H:=((chi_limit.comp (smallArgument_top X)).mul (scaledDen_top x)).mul_const (normDensity x)
    simpa only [first,Function.comp_apply,one_mul] using H
lemma secondScaled_meas(s:ℝ):Measurable (secondScaled s):=by
  unfold secondScaled chiHalf
  exact (((((measurable_const.mul measurable_id).div
      (Real.measurable_sinh.comp (measurable_const.mul measurable_id))).pow_const 2).div
      (measurable_const.add (measurable_id.pow_const 2))).mul (J0_meas.comp (measurable_const.mul measurable_id))).mul
      (J1_meas.comp (measurable_const.mul measurable_id))
lemma secondScaled_bound(s:ℝ){u:ℝ}(U:0<u):‖secondScaled s u‖≤(1+u^2)⁻¹:=by
  have C:=chi_bound (mul_pos pi_pos U)
  have P:0<1+u^2:=by positivity
  have A:0≤chiHalf (π*u)/(1+u^2):=div_nonneg C.1 P.le
  unfold secondScaled
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg A]
  calc _≤chiHalf (π*u)/(1+u^2)*1:=by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_one₀ (J0_bound _) (abs_nonneg _) (J1_bound _)) A
       _≤(1+u^2)⁻¹:=by rw [mul_one,←one_div];exact div_le_div_of_nonneg_right C.2 P.le
lemma secondScaled_L1(s:ℝ):IntegrableOn (secondScaled s) (Ioi (0:ℝ)):=by
  refine integrable_inv_one_add_sq.integrableOn.mono' (secondScaled_meas s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u U
  exact secondScaled_bound s U
theorem second_chart{s:ℝ}(S:0<s):∫x in Ioi (0:ℝ),second s x=∫u in Ioi (0:ℝ),secondScaled s u:=by
  have H:=integral_comp_mul_left_Ioi' (second s) (0:ℝ) S
  rw [mul_zero,smul_eq_mul,←integral_const_mul] at H
  rw [←H]
  apply integral_congr_ae
  filter_upwards with u
  unfold second secondScaled
  rw [show π*(s*u)/s=π*u by field_simp [S.ne']]
  rw [show (s*u)^2+s^2=s^2*(1+u^2) by ring]
  field_simp [S.ne',show 1+u^2≠0 by positivity]
  <;>ring
theorem secondScaled_limit:Tendsto (fun s:ℝ↦∫u in Ioi (0:ℝ),secondScaled s u) atTop (𝓝 0):=by
  have T:Tendsto (fun s:ℝ↦∫u in Ioi (0:ℝ),secondScaled s u) atTop (𝓝 (∫u in Ioi (0:ℝ),(0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u:ℝ↦(1+u^2)⁻¹)
    · exact Eventually.of_forall fun s↦(secondScaled_meas s).aestronglyMeasurable
    · filter_upwards with s
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u U
      exact secondScaled_bound s U
    · exact integrable_inv_one_add_sq.integrableOn
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u U
      have A:Tendsto (fun s:ℝ↦s*u) atTop atTop:=tendsto_id.atTop_mul_const U
      have B:=(((J0_decay.comp A).const_mul (chiHalf (π*u)/(1+u^2))).mul (J1_decay.comp A))
      simpa only [secondScaled,Function.comp_apply,mul_zero] using B
  simpa using T
theorem second_limit:Tendsto (fun s:ℝ↦∫x in Ioi (0:ℝ),second s x) atTop (𝓝 0):=by
  apply secondScaled_limit.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s S
  exact (second_chart S).symm
#print axioms first_limit
#print axioms second_limit
end AdS5CFT4.Localization.WilsonIntegratedLocalStrong

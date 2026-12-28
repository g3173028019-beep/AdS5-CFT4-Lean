import AdS5CFT4.Gauge.TensorZeroScatterOperator
/-! Genuine operator-norm convergence of the nonzero-frequency
scatter tail to the static one. The unbounded optical log gap is
not truncated; a dominated min bound gives uniform convergence in
the lower radial tip and input Banach state. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open AdS5CFT4.Gauge.Chaos.Euler (mulOp)
open scoped Topology
def zeroErr (q:ℂ) (y:ℝ):ℝ:=min (2*logGapBound y) (2*(logGapBound y)^2*‖q‖)
theorem zeroErr_meas (q:ℂ):Measurable (zeroErr q):=by
  unfold zeroErr
  have M:Measurable logGapBound:=by unfold logGapBound;fun_prop
  exact (measurable_const.mul M).min ((measurable_const.mul (M.pow_const 2)).mul measurable_const)
theorem zeroErr_nonneg (q:ℂ) {y:ℝ} (h:y∈Icc (0:ℝ) 1):0≤zeroErr q y:=by unfold zeroErr;positivity [logGap_nonneg h]
theorem zeroErr_integrable (q:ℂ):IntervalIntegrable (zeroErr q) volume 0 1:=by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  have I:IntegrableOn (fun y=>2*logGapBound y) (Ioc (0:ℝ) 1):=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (logGap_integrable.const_mul 2)
  apply I.mono' (zeroErr_meas q).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y h
  have p:y∈Icc (0:ℝ) 1:=⟨h.1.le,h.2⟩
  rw [Real.norm_eq_abs,abs_of_nonneg (zeroErr_nonneg q p)]
  exact min_le_left _ _
def zeroErrIntegral (q:ℂ):ℝ:=∫y in (0:ℝ)..1,zeroErr q y
theorem zeroErrIntegral_nonneg (q:ℂ):0≤zeroErrIntegral q:=
  intervalIntegral.integral_nonneg zero_le_one (fun y h=>zeroErr_nonneg q h)
theorem zeroErrIntegral_limit : Tendsto zeroErrIntegral (𝓝 0) (𝓝 0):=by
  let μ:=volume.restrict (Ioc (0:ℝ) 1)
  have M:∀ᶠ q:ℂ in 𝓝 0,AEStronglyMeasurable (zeroErr q) μ:=Eventually.of_forall (fun q=>(zeroErr_meas q).aestronglyMeasurable)
  have Q:∀ᶠ q:ℂ in 𝓝 0,∀ᵐy ∂μ,‖zeroErr q y‖≤2*logGapBound y:=Eventually.of_forall (fun q=>by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y h
    rw [Real.norm_eq_abs,abs_of_nonneg (zeroErr_nonneg q ⟨h.1.le,h.2⟩)]
    exact min_le_left _ _)
  have I:Integrable (fun y=>2*logGapBound y) μ:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (logGap_integrable.const_mul 2)
  have D:∀ᵐy ∂μ,Tendsto (fun q=>zeroErr q y) (𝓝 0) (𝓝 (0:ℝ)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y h
    have C:Continuous (fun q:ℂ=>zeroErr q y):=by
      unfold zeroErr;exact continuous_const.min (continuous_const.mul continuous_norm)
    simpa [zeroErr,logGap_nonneg (show y∈Icc (0:ℝ) 1 from ⟨h.1.le,h.2⟩)] using C.continuousAt (x:=(0:ℂ)) |>.tendsto
  have E:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun y=>2*logGapBound y) M Q I D
  simp only [integral_zero] at E
  change Tendsto (fun q=>∫y in (0:ℝ)..1,zeroErr q y) _ _
  simpa only [intervalIntegral.integral_of_le zero_le_one,μ] using E
def quotIntegrand (q:ℂ) (B:Band) (U:S) (t y:ℝ):ℂ:=
  gapQuotient q (originTime B y-originTime B t)*amp B U y
theorem quotIntegrable {q:ℂ} (hq:0≤q.re) (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    IntervalIntegrable (quotIntegrand q B U t) volume t 1:=by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
  have I:IntegrableOn (fun y=>cap B U*logGapBound y) (Ioc t 1):=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (logGap_integrable.const_mul _)).mono_set (Ioc_subset_Ioc_left ht.1)
  have M:Measurable (quotIntegrand q B U t):=by
    unfold quotIntegrand gapQuotient
    by_cases e:q=0
    · simp only [if_pos e];exact (Complex.continuous_ofReal.measurable.comp ((originTime_meas B).sub measurable_const)).mul (amp_cont B U).measurable
    · simp only [if_neg e]
      exact (((measurable_const.sub (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp ((originTime_meas B).sub measurable_const))).neg)).div_const _)).mul (amp_cont B U).measurable
  apply I.mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc, (volume.restrict (Ioc t 1)).ae_ne (1:ℝ)] with y hy ne
  have p:y∈Icc (0:ℝ) 1:=⟨ht.1.trans hy.1.le,hy.2⟩
  have a:y<1:=lt_of_le_of_ne hy.2 ne
  have G:=optical_gap_log_bound B ht p hy.1.le a
  have E:originTime B y-originTime B t=T (rad B y)-T (rad B t):=by unfold originTime;rw [if_pos a,if_pos (hy.1.trans a)];ring
  unfold quotIntegrand;rw [norm_mul,E,mul_comm]
  exact mul_le_mul (amp_bound B U y) ((gapQuotient_norm hq G.1).trans G.2) (norm_nonneg _) (cap_nonneg B U)
theorem quotient_scatter_exact {q:ℂ} (h:0≤q.re) (nz:q≠0) (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    scatterC q B U t=∫y in t..1,quotIntegrand q B U t y:=by
  have J:IntervalIntegrable (fun y=>actualKernel q B t y*amp B U y) volume t 1:=by
    unfold actualKernel;simp_rw [mul_assoc]
    exact (bounded_interval (dAmpC_measurable _ B U) (dAmp_closed_bound h B U) t 1).const_mul _
  unfold scatterC;rw [actualKernel_integral]
  unfold tail
  rw [←intervalIntegral.integral_sub ((amp_cont B U).intervalIntegrable t 1) J,←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr_Ioo_of_le ht.2
  intro y p
  have a:y<1:=p.2
  have E:originTime B y-originTime B t=T (rad B y)-T (rad B t):=by unfold originTime;rw [if_pos a,if_pos (p.1.trans a)];ring
  unfold quotIntegrand gapQuotient;dsimp only;rw [if_neg nz,E,kernel_exact q B a]
  unfold dampExponent opticalGap;push_cast
  have N: -(q*(2*((T (rad B y):ℂ)-(T (rad B t):ℂ))))= -(2*q*((T (rad B y):ℂ)-(T (rad B t):ℂ))):=by ring
  rw [N];ring
theorem quotient_zero_exact (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    zeroTail B U t=∫y in t..1,quotIntegrand 0 B U t y:=by rw [zeroTail_integral B U ht];simp [quotIntegrand,gapQuotient]
theorem scatter_zero_change {q:ℂ} (hq:0≤q.re) (nz:q≠0) (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ‖scatterC q B U t-zeroTail B U t‖≤cap B U*zeroErrIntegral q:=by
  rw [quotient_scatter_exact hq nz B U ht,quotient_zero_exact B U ht,
    ←intervalIntegral.integral_sub (quotIntegrable hq B U ht) (quotIntegrable (by simp) B U ht)]
  apply (intervalIntegral.norm_integral_le_integral_norm ht.2).trans
  have I:IntervalIntegrable (fun y=>cap B U*zeroErr q y) volume t 1:=
    ((zeroErr_integrable q).mono (by rw [uIcc_of_le ht.2,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left ht.1) le_rfl).const_mul _
  apply (intervalIntegral.integral_mono_on_of_le_Ioo ht.2 ((quotIntegrable hq B U ht).sub (quotIntegrable (by simp) B U ht)).norm I ?_).trans
  · rw [intervalIntegral.integral_const_mul];apply mul_le_mul_of_nonneg_left _ (cap_nonneg B U)
    exact intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with y h;exact zeroErr_nonneg q ⟨h.1.le,h.2⟩) (zeroErr_integrable q)
  · intro y p
    have a:y∈Icc (0:ℝ) 1:=⟨ht.1.trans p.1.le,p.2.le⟩
    have b:y<1:=p.2
    have G:=optical_gap_log_bound B ht a p.1.le b
    have E:originTime B y-originTime B t=T (rad B y)-T (rad B t):=by unfold originTime;rw [if_pos b,if_pos (p.1.trans b)];ring
    unfold quotIntegrand;rw [←sub_mul,norm_mul,E,mul_comm]
    have K:‖gapQuotient q (T (rad B y)-T (rad B t))-gapQuotient 0 (T (rad B y)-T (rad B t))‖≤zeroErr q y:=by
      rw [show gapQuotient 0 (T (rad B y)-T (rad B t))=((T (rad B y)-T (rad B t):ℝ):ℂ) by simp [gapQuotient]]
      refine (gapQuotient_error hq G.1).trans ?_
      unfold zeroErr
      exact min_le_min (by linarith [G.2]) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ G.1 G.2 2) (by norm_num)) (norm_nonneg _))
    exact mul_le_mul (amp_bound B U y) K (norm_nonneg _) (cap_nonneg B U)
#print axioms scatter_zero_change
#print axioms zeroErrIntegral_limit
end AdS5CFT4.Gauge.TensorMomentum.Static

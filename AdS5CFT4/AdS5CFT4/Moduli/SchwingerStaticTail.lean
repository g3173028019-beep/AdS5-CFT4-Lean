import AdS5CFT4.Localization.VacuumStripMath
import AdS5CFT4.Moduli.SchwingerDiskDictionary
/-! Static finite mass complementary check of the Coulomb Schwinger
threshold (Sato–Yoshida arXiv:1304.7917). Reuse the independently checked
vacuum U-shaped string mathematics of the actual rectangular Wilson
surface. Here the endpoint is z₀>0 and the bare energy retains its
finite W-mass contribution; the z→0 counterterm is NOT taken. -/
noncomputable section
namespace AdS5CFT4.Moduli.SchwingerStatic
open Real Set Filter MeasureTheory
open AdS5CFT4.Localization.VacuumStripMath
open scoped Topology Interval

def tail (q:ℝ):ℝ:=widthConstant-profile q
def bare (t p:ℝ):ℝ:=sqrt (1+p^2)/t^2
def capCost(q:ℝ):ℝ:=sqrt (1-q^4)/q-tail q

theorem slope_interval:IntervalIntegrable turnSlope volume 0 1:=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr slope_integrable
theorem cal_interval:IntervalIntegrable calibrationDensity volume 0 1:=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr calibration_integrable
theorem tail_actual {q:ℝ}(h:q∈Icc (0:ℝ) 1):tail q=∫t in q..1,turnSlope t:=by
  have ss:=slope_interval
  have h1:IntervalIntegrable turnSlope volume 0 q:=ss.mono_set (by rw [uIcc_of_le h.1,uIcc_of_le zero_le_one];exact Icc_subset_Icc le_rfl h.2)
  have h2:IntervalIntegrable turnSlope volume q 1:=ss.mono_set (by rw [uIcc_of_le h.2,uIcc_of_le zero_le_one];exact Icc_subset_Icc h.1 le_rfl)
  have e:=intervalIntegral.integral_add_adjacent_intervals h1 h2
  unfold tail profile
  rw [profile_endpoints.2.symm]
  unfold profile
  linarith
theorem tail_pos {q:ℝ}(hq:q∈Ioo (0:ℝ) 1):0<tail q:=by
  rw [tail_actual ⟨hq.1.le,hq.2.le⟩,intervalIntegral.integral_of_le hq.2.le,integral_Ioc_eq_integral_Ioo]
  apply (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall turnSlope_nonneg)
    (slope_integrable.mono_set (Ioo_subset_Ioo_left hq.1.le))).mpr
  have h:Ioo q 1⊆Function.support turnSlope:=by
    intro t ht
    exact (div_pos (sq_pos_of_pos (hq.1.trans ht.1)) (sqrt_pos.mpr (turnPositive ⟨hq.1.trans ht.1,ht.2⟩))).ne'
  rw [inter_eq_right.mpr h,Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hq.2)
theorem tail_cont:ContinuousOn tail (Icc (0:ℝ) 1):=by
  have h:=intervalIntegral.continuousOn_primitive_interval' slope_interval (a:=0) left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at h
  exact continuousOn_const.sub h
theorem tail_jet {q:ℝ}(hq:q∈Ioo (0:ℝ) 1):HasDerivAt tail (-turnSlope q) q:=
  (profile_derivative hq).const_sub widthConstant
theorem tail_edges:tail 0=widthConstant∧tail 1=0:=by
  simp [tail,profile_endpoints.1,profile_endpoints.2]
theorem cal_tail {q:ℝ}(hq:q∈Ioo (0:ℝ) 1):
    (∫t in q..1,calibrationDensity t)=1+calPrimitive q-2*tail q:=by
  have hs:IntervalIntegrable turnSlope volume q 1:=slope_interval.mono_set (by
    rw [uIcc_of_le hq.2.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc hq.1.le le_rfl)
  have hc:IntervalIntegrable calibrationDensity volume q 1:=cal_interval.mono_set (by
    rw [uIcc_of_le hq.2.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc hq.1.le le_rfl)
  have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.2.le primitive_cont.continuousOn
    (fun t ht=>calPrimitive_derivative ⟨hq.1.trans ht.1,ht.2⟩) (hc.neg.sub (hs.const_mul 2))
  rw [intervalIntegral.integral_sub (f:=fun x=> -calibrationDensity x) (g:=fun x=>2*turnSlope x) hc.neg (hs.const_mul 2),intervalIntegral.integral_neg,intervalIntegral.integral_const_mul,
    ←tail_actual ⟨hq.1.le,hq.2.le⟩] at e
  have v:calPrimitive 1= -1:=by norm_num [calPrimitive]
  rw [v] at e
  linarith
theorem bare_split {t:ℝ}(tp:0<t)(p:ℝ):bare t p=counterDensity t p+1/t^2:=by unfold bare counterDensity;ring
theorem invSq_interval {q:ℝ}(hq:q∈Ioo (0:ℝ) 1):IntervalIntegrable (fun t:ℝ=>1/t^2) volume q 1:=by
  apply ContinuousOn.intervalIntegrable_of_Icc hq.2.le
  exact continuousOn_const.div (continuous_id.pow 2).continuousOn (fun t ht=>by
    change t^2≠0;exact pow_ne_zero _ (hq.1.trans_le ht.1).ne')
theorem invSq_actual {q:ℝ}(hq:q∈Ioo (0:ℝ) 1):
    (∫t in q..1,1/t^2)=1/q-1:=by
  have c:ContinuousOn (fun t:ℝ=> -1/t) (Icc q 1):=
    continuousOn_const.div continuous_id.continuousOn (fun t ht=>(hq.1.trans_le ht.1).ne')
  have d:∀t∈Ioo q 1,HasDerivAt (fun t:ℝ=> -1/t) (1/t^2) t:=by
    intro t ht
    apply ((hasDerivAt_const t (-1:ℝ)).div (hasDerivAt_id t) (hq.1.trans ht.1).ne').congr_deriv
    simp only [id_eq];ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.2.le c d (invSq_interval hq)]
  ring
theorem bare_turn_actual {q:ℝ}(hq:q∈Ioo (0:ℝ) 1):
    (∫t in q..1,bare t (turnSlope t))=capCost q:=by
  have hs:IntervalIntegrable turnSlope volume q 1:=slope_interval.mono_set (by
    rw [uIcc_of_le hq.2.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc hq.1.le le_rfl)
  have hc:IntervalIntegrable calibrationDensity volume q 1:=cal_interval.mono_set (by
    rw [uIcc_of_le hq.2.le,uIcc_of_le zero_le_one];exact Icc_subset_Icc hq.1.le le_rfl)
  have e:(∫t in q..1,bare t (turnSlope t))=∫t in q..1,(calibrationDensity t+turnSlope t)+1/t^2:=by
    simp only [intervalIntegral.integral_of_le hq.2.le,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have h:t∈Ioo (0:ℝ) 1:=⟨hq.1.trans ht.1,ht.2⟩
    change bare t (turnSlope t)=calibrationDensity t+turnSlope t+1/t^2
    rw [bare_split h.1,calibration_saturates h]
  rw [e,intervalIntegral.integral_add (hc.add hs) (invSq_interval hq),intervalIntegral.integral_add hc hs,
    cal_tail hq,←tail_actual ⟨hq.1.le,hq.2.le⟩,invSq_actual hq,calPrimitive_eq hq]
  unfold capCost;ring

#print axioms tail_actual
#print axioms tail_pos
#print axioms tail_jet
#print axioms bare_turn_actual
end AdS5CFT4.Moduli.SchwingerStatic

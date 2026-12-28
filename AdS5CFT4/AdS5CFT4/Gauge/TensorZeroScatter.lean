import AdS5CFT4.Gauge.TensorZeroKernelQuotient
/-! Actual zero-frequency optical scatter operator with integrable
unbounded log gap. It acts on the same continuous horizon-band space
as the genuine nonzero-frequency kernels. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Static
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.ShearSpectral
open AdS5CFT4.Gauge.ShearSpectral.RealFrequency
open AdS5CFT4.Gauge.ShearSpectral.ComplexDamped
open AdS5CFT4.Gauge.BulkSound (S extn ext_val)
open AdS5CFT4.Gauge.ShearVolterra (Seg)
open scoped Topology
def originTime (B:Band) (y:ℝ):ℝ:=if y<1 then T (rad B y)-T (rad B 0) else 0
theorem originTime_bound (B:Band) {y:ℝ} (hy:y∈Icc (0:ℝ) 1):
    0≤originTime B y ∧ originTime B y≤logGapBound y:=by
  by_cases e:y<1
  · unfold originTime;rw [if_pos e];exact optical_gap_log_bound B (by norm_num) hy hy.1 e
  · unfold originTime;rw [if_neg e];exact ⟨le_rfl,logGap_nonneg hy⟩
theorem originTime_meas (B:Band):Measurable (originTime B):=by
  unfold originTime
  have M:Measurable T:=by unfold T;fun_prop
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) ((M.comp (rad_cont B).measurable).sub measurable_const) measurable_const
theorem originTime_cont (B:Band) {t:ℝ} (ht:t<1):ContinuousAt (originTime B) t:=by
  have r:=rad_interior B ht
  apply (((dT ⟨by linarith [r.1],r.2⟩).continuousAt.comp (rad_cont B).continuousAt).sub continuousAt_const).congr
  filter_upwards [Iio_mem_nhds ht] with y (hy:y<1)
  unfold originTime;rw [if_pos hy];rfl
def timeAmp (B:Band) (U:S) (y:ℝ):ℂ:=(originTime B y:ℂ)*amp B U y
theorem timeAmp_integrable (B:Band) (U:S):IntervalIntegrable (timeAmp B U) volume 0 1:=by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  have I:IntegrableOn (fun y=>cap B U*logGapBound y) (Ioc (0:ℝ) 1):=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (logGap_integrable.const_mul _)
  have M:Measurable (timeAmp B U):=(Complex.continuous_ofReal.measurable.comp (originTime_meas B)).mul (amp_cont B U).measurable
  apply I.mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y h
  have p:y∈Icc (0:ℝ) 1:=⟨h.1.le,h.2⟩
  unfold timeAmp;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (originTime_bound B p).1,mul_comm]
  exact mul_le_mul (amp_bound B U y) (originTime_bound B p).2 (originTime_bound B p).1 (cap_nonneg B U)
def zeroTail (B:Band) (U:S) (t:ℝ):ℂ:=
  tail (timeAmp B U) t-(originTime B t:ℂ)*tail (amp B U) t
theorem zeroTail_integral (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    zeroTail B U t=∫ y in t..1,((originTime B y-originTime B t:ℝ):ℂ)*amp B U y:=by
  have I:IntervalIntegrable (timeAmp B U) volume t 1:=
    (timeAmp_integrable B U).mono (by rw [uIcc_of_le ht.2,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left ht.1) le_rfl
  have A:IntervalIntegrable (fun y=>(originTime B t:ℂ)*amp B U y) volume t 1:=
    ((amp_cont B U).intervalIntegrable ..).const_mul _
  unfold zeroTail tail
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub I A]
  congr 1;funext y;unfold timeAmp;push_cast;ring
theorem zeroTail_bound (B:Band) (U:S) {t:ℝ} (ht:t∈Icc (0:ℝ) 1):
    ‖zeroTail B U t‖≤cap B U*(∫y in t..1,logGapBound y):=by
  by_cases e:t=1
  · subst t;simp [zeroTail,tail]
  have I:IntervalIntegrable (fun y=>((originTime B y-originTime B t:ℝ):ℂ)*amp B U y) volume t 1:=by
    have A:IntervalIntegrable (timeAmp B U) volume t 1:=
      (timeAmp_integrable B U).mono (by rw [uIcc_of_le ht.2,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left ht.1) le_rfl
    have C:=A.sub (((amp_cont B U).intervalIntegrable t 1).const_mul (originTime B t:ℂ))
    convert C using 1;funext y;unfold timeAmp;push_cast;ring
  have L:IntervalIntegrable logGapBound volume t 1:=
    logGap_integrable.mono (by rw [uIcc_of_le ht.2,uIcc_of_le zero_le_one];exact Icc_subset_Icc_left ht.1) le_rfl
  rw [zeroTail_integral B U ht]
  have M:=intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) ht.2
    (f:=fun y=>((originTime B y-originTime B t:ℝ):ℂ)*amp B U y)
    (g:=fun y=>cap B U*logGapBound y) ?_ (L.const_mul _)
  · rw [intervalIntegral.integral_const_mul] at M;exact M
  · filter_upwards [volume.ae_ne (1:ℝ)] with y ne hy
    have a:y∈Icc (0:ℝ) 1:=⟨ht.1.trans hy.1.le,hy.2⟩
    have b:y<1:=lt_of_le_of_ne hy.2 ne
    have G:=optical_gap_log_bound B ht a hy.1.le b
    have E:originTime B y-originTime B t=T (rad B y)-T (rad B t):=by unfold originTime;rw [if_pos b,if_pos (hy.1.trans b)];ring
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,E,abs_of_nonneg G.1,mul_comm]
    exact mul_le_mul (amp_bound B U y) G.2 G.1 (cap_nonneg B U)
theorem zeroTail_cont (B:Band) (U:S):ContinuousOn (zeroTail B U) (Icc (0:ℝ) 1):=by
  have A:ContinuousOn (tail (timeAmp B U)) (Icc (0:ℝ) 1):=by
    rw [←uIcc_of_le zero_le_one]
    exact intervalIntegral.continuousOn_primitive_interval_left ((intervalIntegrable_iff' (by finiteness)).mp (timeAmp_integrable B U))
  intro t ht
  rcases ht.2.eq_or_lt with e|e
  · subst t
    have D:zeroTail B U 1=0:=by simp [zeroTail,tail]
    rw [ContinuousWithinAt,D]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have L:ContinuousOn (fun t:ℝ=>∫y in t..1,logGapBound y) (Icc (0:ℝ) 1):=by
      rw [←uIcc_of_le zero_le_one];exact intervalIntegral.continuousOn_primitive_interval_left ((intervalIntegrable_iff' (by finiteness)).mp logGap_integrable)
    have T:Tendsto (fun t:ℝ=>cap B U*(∫y in t..1,logGapBound y)) (𝓝[Icc (0:ℝ) 1] 1) (𝓝 0):=by
      simpa using ((L 1 (by norm_num)).tendsto.const_mul (cap B U))
    apply squeeze_zero' _ _ T
    · exact Eventually.of_forall fun _=>norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with t p;exact zeroTail_bound B U p
  · unfold zeroTail
    exact (A t ht).sub ((Complex.continuous_ofReal.continuousAt.comp (originTime_cont B e)).continuousWithinAt.mul ((tail_cont (amp_cont B U).measurable (amp_bound B U)) t ht))
#print axioms zeroTail_bound
#print axioms zeroTail_cont
end AdS5CFT4.Gauge.TensorMomentum.Static

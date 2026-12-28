import AdS5CFT4.Gauge.SphereTensorBoundary
/-! Actual small-frequency EF slope space on z=H/r. The previously
checked static x=1−z² weighted averaging kernel is reused with a
complex-valued profile, and the singular-looking UV endpoint is
controlled by the same bounded measure. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor.Dynamic
open AdS5CFT4.Gauge.ShearVolterra (Seg clip clipC)
open AdS5CFT4.Gauge.SphereTensor (sample sample_m sample_x_cont)
open Real Complex Filter Set MeasureTheory
open scoped Topology Interval
abbrev CSpace := AdS5CFT4.Gauge.ShearVolterra.Space
def profile(w:CSpace)(z:ℝ):ℂ:=1-∫t in z..1,w (clip t)
theorem profile_cont(w:CSpace):Continuous (profile w):=by
  have C:=w.continuous.comp clipC
  have J:Continuous (fun z:ℝ=>∫t in (1:ℝ)..z,w (clip t)):=
    intervalIntegral.continuous_primitive (fun p q=>C.intervalIntegrable p q) 1
  have E:profile w=(fun z=>1+∫t in (1:ℝ)..z,w (clip t)):=by funext z;unfold profile;rw [intervalIntegral.integral_symm];ring
  rw [E];exact continuous_const.add J
theorem profile_jet(w:CSpace)(z:ℝ):HasDerivAt (profile w) (w (clip z)) z:=by
  have C:=w.continuous.comp clipC
  have J:=intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable 1 z)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter (C.continuousAt (x:=z))
  have E:profile w=(fun z=>1+∫t in (1:ℝ)..z,w (clip t)):=by funext z;unfold profile;rw [intervalIntegral.integral_symm];ring
  rw [E];exact J.const_add 1
theorem profile_diff_bound(w v:CSpace)(z:Seg):‖profile w z-profile v z‖≤‖w-v‖:=by
  have A:IntervalIntegrable (fun t=>w (clip t)) volume z 1:=(w.continuous.comp clipC).intervalIntegrable _ _
  have B:IntervalIntegrable (fun t=>v (clip t)) volume z 1:=(v.continuous.comp clipC).intervalIntegrable _ _
  have E:profile w z-profile v z= -(∫t in (z:ℝ)..1,(w-v) (clip t)):=by
    unfold profile
    rw [show (∫t in (z:ℝ)..1,(w-v) (clip t))=(∫t in (z:ℝ)..1,w (clip t)-v (clip t)) by rfl,intervalIntegral.integral_sub A B]
    ring
  rw [E,norm_neg]
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(z:ℝ)) (b:=1)
    (fun t _=>(w-v).norm_coe_le_norm (clip t))
  simp only [abs_of_nonneg (sub_nonneg.mpr z.property.2)] at H
  exact H.trans (by nlinarith [mul_nonneg z.property.1 (norm_nonneg (w-v))])
theorem profile_bound(w:CSpace)(z:Seg):‖profile w z‖≤1+‖w‖:=by
  have H:=profile_diff_bound w 0 z
  have Z:profile 0 z=1:=by simp [profile]
  rw [Z,sub_zero] at H
  calc
    _=‖1+(profile w z-1)‖:=by ring_nf
    _≤‖(1:ℂ)‖+‖profile w z-1‖:=norm_add_le _ _
    _≤_:=by simpa using add_le_add_left H 1
def toX(z:Seg):Seg:=⟨1-(z:ℝ)^2,⟨by nlinarith [mul_le_mul_of_nonneg_left z.property.2 z.property.1],by nlinarith [sq_nonneg (z:ℝ)]⟩⟩
def fromX(x:Seg):Seg:=⟨sqrt (1-(x:ℝ)),⟨sqrt_nonneg _,by calc
  sqrt (1-(x:ℝ)) ≤ sqrt 1 := sqrt_le_sqrt (by linarith [x.property.1])
  _ = 1 := sqrt_one⟩⟩
def sampleZ(z:Seg)(t:ℝ):Seg:=fromX (sample (toX z) t)
lemma toX_cont:Continuous toX:=by apply Continuous.subtype_mk;fun_prop
lemma fromX_cont:Continuous fromX:=by apply Continuous.subtype_mk;fun_prop
lemma sampleZ_m(z:Seg):Measurable (sampleZ z):=fromX_cont.measurable.comp (sample_m _)
lemma sampleZ_cont {t:ℝ}(ht:0<(clip t:ℝ)):Continuous (fun z:Seg=>sampleZ z t):=
  fromX_cont.comp ((sample_x_cont ht).comp toX_cont)
def avg(w:CSpace)(z:Seg):ℂ:=∫t in (0:ℝ)..1,profile w (sampleZ z t)
theorem avg_cont(w:CSpace):Continuous (avg w):=by
  apply intervalIntegral.continuous_of_dominated_interval (bound:=fun _=>1+‖w‖)
  · intro z
    exact ((profile_cont w).measurable.comp (measurable_subtype_coe.comp (sampleZ_m z))).aestronglyMeasurable
  · intro z
    exact Eventually.of_forall fun t _=>profile_bound w (sampleZ z t)
  · exact intervalIntegrable_const
  apply Eventually.of_forall
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  have hp:0<(clip t:ℝ):=by rw [clip,projIcc_of_mem zero_le_one (Ioc_subset_Icc_self ht)];exact ht.1
  exact (profile_cont w).comp (continuous_subtypeVal.comp (sampleZ_cont hp))
theorem avg_integrable(w:CSpace)(z:Seg):IntervalIntegrable (fun t=>profile w (sampleZ z t)) volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply (integrableOn_const (C:=1+‖w‖) (by simp)).mono'
  · exact ((profile_cont w).measurable.comp (measurable_subtype_coe.comp (sampleZ_m z))).aestronglyMeasurable
  · exact Eventually.of_forall fun t=>profile_bound w (sampleZ z t)
theorem avg_diff_bound(w v:CSpace)(z:Seg):‖avg w z-avg v z‖≤‖w-v‖:=by
  unfold avg
  rw [←intervalIntegral.integral_sub (avg_integrable w z) (avg_integrable v z)]
  have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
    (fun t _=>profile_diff_bound w v (sampleZ z t))
  simpa using H
#print axioms profile_jet
#print axioms profile_diff_bound
#print axioms avg_cont
#print axioms avg_diff_bound
end AdS5CFT4.Gauge.SphereTensor.Dynamic

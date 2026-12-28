import AdS5CFT4.Gauge.SphereTensorDynamicFixed
import AdS5CFT4.Gauge.MagneticWaveFrames
/-! Actual integrated EF identity: the angular part uses the complex
pushforward of the real weighted compact static frame; the frequency
part uses the already checked affine substitution for arbitrary slopes.
No division by frequency occurs. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor.Dynamic
open AdS5CFT4.Gauge.ShearVolterra (Seg clip clipC integralOp)
open Real Complex Filter Set MeasureTheory
open scoped Interval Topology
def angularField(w:CSpace)(x:Seg):ℂ:=profile w (fromX x)
theorem angular_cont(w:CSpace):Continuous (angularField w):=
  (profile_cont w).comp (continuous_subtypeVal.comp fromX_cont)
def angularWeight(w:CSpace)(x:ℝ):ℂ:=angularField w (clip x)/(1-(x:ℂ))^2
def angularPrimitive(w:CSpace)(x:ℝ):ℂ:=∫t in (0:ℝ)..x,angularWeight w t
theorem angular_jet(w:CSpace){x:ℝ}(hx:0≤x)(hu:x<1):
    HasDerivAt (angularPrimitive w) (angularWeight w x) x:=by
  have N:∀v<1,ContinuousAt (angularWeight w) v:=by
    intro v hv
    apply ((angular_cont w).comp clipC).continuousAt.div
      ((continuous_const.sub Complex.continuous_ofReal).pow 2).continuousAt
    apply pow_ne_zero
    intro E
    have B:=congrArg Complex.re E
    simp at B
    linarith
  have C:Measurable (angularWeight w):=by
    unfold angularWeight
    exact ((angular_cont w).comp clipC).measurable.div (by fun_prop)
  have J:IntervalIntegrable (angularWeight w) volume 0 x:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    intro v hv
    exact (N v (hv.2.trans_lt hu)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right J C.stronglyMeasurable.stronglyMeasurableAtFilter (N x hu)
theorem angular_frame(w:CSpace){x:Seg}(hx:0<(x:ℝ))(hu:(x:ℝ)<1):
    angularPrimitive w x=((x:ℂ)/(1-(x:ℂ)))*(∫t in (0:ℝ)..1, angularField w (SphereTensor.sample x t)):=by
  have J:∀t∈uIcc (0:ℝ) 1,HasDerivAt (fun t=>angularPrimitive w (rawMap x t))
      (((x:ℂ)/(1-(x:ℂ)))*angularField w (SphereTensor.sample x t)) t:=by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have E:=raw_sample (x:=x) t ht
    have P:0≤rawMap x t:=by rw [←E];exact (SphereTensor.sample x t).property.1
    have R:rawMap x t<1:=by rw [←E];exact (y_range x t).2.trans_lt hu
    have D:=angular_jet w P R
    apply (D.scomp t (raw_jet hx hu ht.1)).congr_deriv
    rw [Complex.real_smul]
    have K:clip (rawMap x t)=SphereTensor.sample x t:=by
      apply Subtype.ext
      rw [clip,projIcc_of_mem zero_le_one ⟨P,R.le⟩,E]
    unfold angularWeight rawD
    rw [K]
    have Q:1-rawMap x t=(1-(x:ℝ))/(1-x+(x:ℝ)*t):=by
      unfold rawMap
      field_simp [(raw_den_pos hx hu ht.1).ne'] <;>ring
    have QC:1-(rawMap (x:ℝ) t:ℂ)=(1-(x:ℂ))/(1-(x:ℂ)+(x:ℂ)*(t:ℂ)):=by exact_mod_cast Q
    rw [QC]
    push_cast
    have N:1-(x:ℂ)+(x:ℂ)*(t:ℂ)≠0:=by
      exact_mod_cast (raw_den_pos hx hu ht.1).ne'
    have M:1-(x:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr hu).ne'
    field_simp [N,M] <;>ring
  have I:IntervalIntegrable (fun t=>angularField w (SphereTensor.sample x t)) volume 0 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    apply (integrableOn_const (C:=1+‖w‖) (by simp)).mono'
    · exact ((angular_cont w).measurable.comp (sample_m x)).aestronglyMeasurable
    · exact Eventually.of_forall fun t=>profile_bound w (fromX (SphereTensor.sample x t))
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt J (I.const_mul _)
  rw [intervalIntegral.integral_const_mul] at E
  have P:rawMap (x:ℝ) 1=x:=by unfold rawMap;rw [show 1-(x:ℝ)+x*1=1 by ring,mul_one,div_one]
  have Z:rawMap (x:ℝ) 0=0:=by simp [rawMap]
  rw [P,Z] at E
  simpa [angularPrimitive] using E.symm
theorem angular_avg_frame(w:CSpace){z:Seg}(hz:0<(z:ℝ))(h1:(z:ℝ)<1):
    angularPrimitive w (toX z)=(1-(z:ℂ)^2)/(z:ℂ)^2*avg w z:=by
  have P:0<(toX z:ℝ):=by change 0<1-(z:ℝ)^2;nlinarith [mul_pos hz (sub_pos.mpr h1)]
  have R:(toX z:ℝ)<1:=by change 1-(z:ℝ)^2<1;nlinarith [sq_pos_of_pos hz]
  rw [angular_frame w P R]
  change ((1-(z:ℝ)^2:ℝ):ℂ)/(1-((1-(z:ℝ)^2:ℝ):ℂ))*avg w z=_
  push_cast
  ring
open AdS5CFT4.Gauge.MagneticShear.Compact in
theorem frequency_frame(w:CSpace){z:Seg}(hz:0<(z:ℝ)):
    (1-(z:ℂ))*(freqNum z-integralOp w z)=
      profile w z-(z:ℂ)^3*(1+∫t in (z:ℝ)..1,weightAt w t):=by
  have E:=neutral_frame w z hz
  change ((1-(z:ℝ):ℝ):ℂ)*integralOp w z=_ at E
  push_cast at E
  unfold profile freqNum valAt at *
  push_cast
  linear_combination -E
#print axioms angular_avg_frame
#print axioms frequency_frame
end AdS5CFT4.Gauge.SphereTensor.Dynamic

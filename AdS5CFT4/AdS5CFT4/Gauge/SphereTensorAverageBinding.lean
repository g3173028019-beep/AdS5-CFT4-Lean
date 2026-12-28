import AdS5CFT4.Gauge.SphereTensorFixed
/-! Exact compact radial average substitution: y=xt/(1−x+xt)
changes the measure (1−y)^−2 dy into x/(1−x) dt. The bounded
fixed-point operator is thereby bound to the physical weighted
radial equation and not merely an auxiliary contraction. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereTensor
open AdS5CFT4.Gauge.ShearVolterra (Seg clip clipC)
open Real Set Filter MeasureTheory
open scoped Topology Interval
def rawMap(x t:ℝ):ℝ:=x*t/(1-x+x*t)
def rawD(x t:ℝ):ℝ:=x*(1-x)/(1-x+x*t)^2
lemma raw_den_pos {x t:ℝ}(hx:0<x)(hu:x<1)(ht:0≤t):
    0<1-x+x*t:=add_pos_of_pos_of_nonneg (sub_pos.mpr hu) (mul_nonneg hx.le ht)
theorem raw_jet {x t:ℝ}(hx:0<x)(hu:x<1)(ht:0≤t):
    HasDerivAt (rawMap x) (rawD x t) t:=by
  have D:HasDerivAt (fun v:ℝ=>1-x+x*v) x t:=by
    simpa using ((hasDerivAt_id' t).const_mul x).const_add (1-x)
  convert ((hasDerivAt_id' t).const_mul x).div D (raw_den_pos hx hu ht).ne' using 1
  · rfl
  · unfold rawD;field_simp [(raw_den_pos hx hu ht).ne'] <;>ring
theorem raw_sample {x:Seg}(t:ℝ)(ht:t∈Icc 0 1):
    (sample x t:ℝ)=rawMap x t:=by
  change y x t=rawMap x t
  unfold y den rawMap
  rw [clip,projIcc_of_mem zero_le_one ht]
def weighted(f:Space)(t:ℝ):ℝ:=f (clip t)/(1-t)^2
def cumulative(f:Space)(u:ℝ):ℝ:=∫v in (0:ℝ)..u,weighted f v
theorem cumulative_jet(f:Space){u:ℝ}(hu:0≤u)(h1:u<1):
    HasDerivAt (cumulative f) (weighted f u) u:=by
  have N:∀v<1,ContinuousAt (weighted f) v:=by
    intro v hv
    have P:Continuous (fun t:ℝ=>f (clip t)):=f.continuous.comp clipC
    have Q:Continuous (fun t:ℝ=>(1-t)^2):=by fun_prop
    exact P.continuousAt.div Q.continuousAt (pow_ne_zero _ (sub_ne_zero.mpr hv.ne'))
  have M:Measurable (weighted f):=by
    unfold weighted
    exact (f.continuous.comp clipC).measurable.div (by fun_prop)
  have I:IntervalIntegrable (weighted f) volume 0 u:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu]
    intro v hv
    exact (N v (hv.2.trans_lt h1)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right I
    M.stronglyMeasurable.stronglyMeasurableAtFilter (N u h1)
theorem actual_weighted_substitution(f:Space){x:Seg}(hx:0<(x:ℝ))(hu:(x:ℝ)<1):
    cumulative f x=(x:ℝ)/(1-x)*avg f x:=by
  have J:∀t∈Icc (0:ℝ) 1,HasDerivAt (fun t=>cumulative f (rawMap x t))
      ((x:ℝ)/(1-x)*f (sample x t)) t:=by
    intro t ht
    have E:=raw_sample (x:=x) t ht
    have P:0≤rawMap x t:=by rw [←E];exact (sample x t).property.1
    have R:rawMap x t<1:=by rw [←E];exact (y_range x t).2.trans_lt hu
    have H:=cumulative_jet f P R
    have D:=raw_jet hx hu ht.1
    apply (H.comp t D).congr_deriv
    unfold weighted rawD
    have K:clip (rawMap x t)=sample x t:=by
      apply Subtype.ext
      rw [clip,projIcc_of_mem zero_le_one ⟨P,R.le⟩,E]
    rw [K]
    have Q:1-rawMap x t=(1-(x:ℝ))/(1-x+(x:ℝ)*t):=by
      unfold rawMap
      field_simp [(raw_den_pos hx hu ht.1).ne'] <;>ring
    rw [Q]
    field_simp [(raw_den_pos hx hu ht.1).ne',(sub_pos.mpr hu).ne'] <;>ring
  have I:IntervalIntegrable (fun t=>(x:ℝ)/(1-x)*f (sample x t)) volume 0 1:=
    (avg_integrable f x).const_mul _
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht=>J t (by rwa [uIcc_of_le zero_le_one] at ht)) I
  rw [intervalIntegral.integral_const_mul] at E
  have P:rawMap (x:ℝ) 1=x:=by
    unfold rawMap
    rw [show 1-(x:ℝ)+(x:ℝ)*1=1 by ring,mul_one,div_one]
  have Z:rawMap (x:ℝ) 0=0:=by simp [rawMap]
  rw [P,Z] at E
  simpa [cumulative,avg] using E.symm
#print axioms raw_jet
#print axioms actual_weighted_substitution
end AdS5CFT4.Gauge.SphereTensor

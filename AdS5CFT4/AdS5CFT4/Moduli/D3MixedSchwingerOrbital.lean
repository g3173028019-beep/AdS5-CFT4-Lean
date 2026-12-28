import AdS5CFT4.Moduli.D3GradientMehlerInitial
import AdS5CFT4.Moduli.D3DoubleSchwinger
/-! Four-dimensional local W orbital heat kernel on the actual
selected mixed background: xy Landau plane, one Mehler
direction with mass-squared M²+b²x₃², one free dimension.
The normalization differs from treating both planes as
orbital Landau planes. At the probe position x₃=0 the
actual kernel has the following finite small-field factor.
-/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Real MeasureTheory Set Filter
open scoped Topology
def freeOne(t:ℝ):ℝ:=(∫p:ℝ,exp (-t*p^2))/(2*π)
theorem actual_free_one {t:ℝ}(tp:0<t):freeOne t=1/sqrt (4*π*t):=by
  unfold freeOne
  rw [integral_gaussian]
  have A:0≤sqrt (π/t)/(2*π):=by positivity
  have B:0≤1/sqrt (4*π*t):=by positivity
  have E:(sqrt (π/t)/(2*π))^2=(1/sqrt (4*π*t))^2:=by
    rw [div_pow,sq_sqrt (by positivity),div_pow,sq_sqrt (by positivity)]
    field_simp [pi_pos.ne',tp.ne'] <;>ring
  have R:|sqrt (π/t)/(2*π)|=|1/sqrt (4*π*t)|:=(sq_eq_sq_iff_abs_eq_abs _ _).mp E
  rwa [abs_of_nonneg A,abs_of_nonneg B] at R
def gradientOne(b t:ℝ):ℝ:=if b=0 then freeOne t else oscKernel (abs b) t 0 0
theorem actual_gradient_trace {t:ℝ}(tp:0<t)(b:ℝ):
    gradientOne b t=1/sqrt (4*π*t)/sqrt (shc (2*b*t)):=by
  by_cases h:b=0
  · simp [gradientOne,h,actual_free_one tp,shc_zero]
  have bp:0 < (abs b):=abs_pos.mpr h
  have nt:2*(abs b)*t≠0:=by positivity
  have sa:shc (2*(abs b)*t)=shc (2*b*t):=by
    calc _=shc |2*b*t|:=by rw [abs_mul,abs_mul,abs_of_pos tp];norm_num
      _=_:=shc_abs _
  rw [←sa,shc_value nt]
  simp [gradientOne,h,oscKernel,oscAmp]
  have a:0<amp (2*(abs b)) t:=by unfold amp;positivity
  have v:0<sinh (2*(abs b)*t):=sinh_pos_iff.mpr (by positivity)
  have E:(sqrt (amp (2*(abs b)) t))^2=
      (1/sqrt (4*π*t)/sqrt (sinh (2*(abs b)*t)/(2*(abs b)*t)))^2:=by
    rw [sq_sqrt a.le,div_pow,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    unfold amp
    field_simp [pi_pos.ne',tp.ne',bp.ne',v.ne']
  have J:|sqrt (amp (2*(abs b)) t)|=|1/sqrt (4*π*t)/sqrt (sinh (2*(abs b)*t)/(2*(abs b)*t))|:=(sq_eq_sq_iff_abs_eq_abs _ _).mp E
  have rhs:0≤1/sqrt (4*π*t)/sqrt (sinh (2*(abs b)*t)/(2*(abs b)*t)):=by positivity
  rw [abs_of_nonneg (sqrt_nonneg _),abs_of_nonneg rhs] at J
  simpa [one_div] using J
def mixedOrbital(a b t:ℝ):ℝ:=planeTrace a t*freeOne t*gradientOne b t
theorem exact_mixed_orbital {t:ℝ}(tp:0<t)(a b:ℝ):
    mixedOrbital a b t=1/(4*π*t)^2/(shc (a*t)*sqrt (shc (2*b*t))) :=by
  rw [mixedOrbital,plane_trace tp,actual_free_one tp,actual_gradient_trace tp]
  have p:0<sqrt (4*π*t):=by positivity
  have ha:0<shc (a*t):=zero_lt_one.trans_le (shc_bounds _).1
  have hb:0<sqrt (shc (2*b*t)):=sqrt_pos.mpr (zero_lt_one.trans_le (shc_bounds _).1)
  field_simp [p.ne',pi_pos.ne',tp.ne',ha.ne',hb.ne']
  rw [sq_sqrt (by positivity:0≤4*π*t)]
#print axioms actual_free_one
#print axioms actual_gradient_trace
#print axioms exact_mixed_orbital
end AdS5CFT4.Moduli.Schwinger

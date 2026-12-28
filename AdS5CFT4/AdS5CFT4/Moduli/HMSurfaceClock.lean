import AdS5CFT4.Moduli.HMSheet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! Physical time anchoring of the reflected two-sided sheet. The static
time equals zero at the turning point, while the ingoing EF clock is the
actual finite-part tortoise there. Ingoing tangents are nonsingular through
the right horizon; left tangents use the reflected outgoing chart. -/
noncomputable section
namespace AdS5CFT4.Moduli.HM
open Real Set Filter MeasureTheory
open scoped Topology Interval
def tortoise(x:ℝ):ℝ:=(log ((x-1)/(x+1)))/4+(arctan x-Real.pi/2)/2
theorem tortoise_derivative {x:ℝ}(hx:0<x)(hz:x≠1):
    HasDerivAt tortoise (1/unscaledF x) x:=by
  have n: x+1≠0:=by positivity
  have m:x-1≠0:=sub_ne_zero.mpr hz
  have d:=((((hasDerivAt_id x).sub_const 1).div ((hasDerivAt_id x).add_const 1) n).log (div_ne_zero m n)).div_const 4
  have k:=d.add (((hasDerivAt_arctan x).sub_const (Real.pi/2)).div_const 2)
  apply k.congr_deriv;unfold unscaledF;dsimp
  have g:x^4-1≠0:=by
    rw [show x^4-1=(x-1)*(x+1)*(x^2+1) by ring];exact mul_ne_zero (mul_ne_zero m n) (by positivity)
  field_simp [hx.ne',n,m,g,ne_of_gt (by positivity:0<1+x^2)] <;> ring
theorem tortoise_UV:Tendsto tortoise atTop (𝓝 0):=by
  have divz:Tendsto (fun x:ℝ=>2/(x+1)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)
  have R:= (divz.const_sub 1).congr' (show (fun x:ℝ=>1-2/(x+1))=ᶠ[atTop] fun x=>(x-1)/(x+1) by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx;field_simp [ne_of_gt (by positivity:0<x+1)];ring)
  have lr:=((R.log (by norm_num)).div_const 4).add (((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).sub_const (Real.pi/2)).div_const 2)
  change Tendsto (fun x=>(log ((x-1)/(x+1)))/4+(arctan x-Real.pi/2)/2) atTop (𝓝 0);simpa using lr
def ingoingTime(a y:ℝ):ℝ:=tortoise a+∫s in (0:ℝ)..y,clockElement a s
def outgoingTime(a y:ℝ):ℝ:= -ingoingTime a y
theorem cont_area {a:ℝ}(h:critical<a):Continuous (areaElement a):=by
  apply Continuous.div (f:=fun y=>2*(depth a y)^4) (g:=tipD a)
  · unfold depth;fun_prop
  · unfold tipD d2 depth eps;fun_prop
  · exact fun y=>(tipD_pos h y).ne'
theorem cont_clock {a y:ℝ}(h:a∈Ioo critical 1)(ch:chart a y):ContinuousAt (clockElement a) y:=by
  exact (cont_area h.1).continuousAt.div (((signed_diff h y).continuousAt).add (continuousAt_const (y:=eng a))) ch.ne'
theorem clock_int {a:ℝ}(h:a∈Ioo critical 1){l u:ℝ}(hl:0≤l)(hu:0≤u):IntervalIntegrable (clockElement a) volume l u:=by
  apply ContinuousOn.intervalIntegrable;intro z hz
  exact (cont_clock h (right_chart h (le_trans (le_min hl hu) hz.1))).continuousWithinAt
theorem clock_deriv {a y:ℝ}(h:a∈Ioo critical 1)(hy:0≤y):HasDerivAt (ingoingTime a) (clockElement a y) y:=by
  have measurable:Measurable (clockElement a):=by unfold clockElement areaElement S eng tipD d2 depth;fun_prop
  exact (intervalIntegral.integral_hasDerivAt_right (clock_int h (le_refl _) hy)
    measurable.stronglyMeasurable.stronglyMeasurableAtFilter (cont_clock h (right_chart h hy))).const_add _
theorem symmetric_tip(a:ℝ):ingoingTime a 0-tortoise a=0 ∧ outgoingTime a 0+tortoise a=0:=by simp [ingoingTime,outgoingTime]
theorem right_horizon {a:ℝ}(h:a∈Ioo critical 1):
    depth a (sqrt (1-a))=1 ∧ 0<S a (sqrt (1-a))+eng a ∧
    S a (sqrt (1-a))=eng a:=by
  have pos:=sub_pos.mpr h.2
  have d:depth a (sqrt (1-a))=1:=by rw [depth,sq_sqrt pos.le];ring
  refine ⟨d,right_chart h (sqrt_nonneg _),?_⟩
  apply (sq_eq_sq₀ (mul_nonneg (sqrt_nonneg _) (tipD_pos h.1 _).le) (eng_pos h).le).mp
  change S a (sqrt (1-a))^2=eng a^2
  rw [signed_identity h,d];ring
#print axioms tortoise_derivative
#print axioms clock_deriv
#print axioms right_horizon
end AdS5CFT4.Moduli.HM

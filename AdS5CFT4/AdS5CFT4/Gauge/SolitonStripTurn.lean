import AdS5CFT4.Gauge.SolitonStripWidth
/-! Signed local turning chart y with t=y². The apparent
square-root divergence of dx/dr is removed in actual induced
coordinates; a smooth nonzero x tangent and even r(y) join the
reflected sheets at r=a>1. No global minimization criterion. -/
noncomputable section
namespace AdS5CFT4.Gauge.SolitonStrip
open Real Set MeasureTheory Filter
open scoped Interval Topology
def turnDen(b y:ℝ):ℝ:=(2-y^2)*(1+(1-y^2)^2+(1-b)*(1-y^2)^4)
def turnSlope(a y:ℝ):ℝ:=
  2*sqrt (1-bval a)*(1-y^2)^3/
    (a*sqrt (A (bval a) (y^2))*sqrt (turnDen (bval a) y))
def turnCurve(a y:ℝ):ℝ:=∫z in (0:ℝ)..y,turnSlope a z
theorem turnDen_pos {b y:ℝ}(hb:b∈Icc (0:ℝ) 1)(h:y^2<1):0<turnDen b y:=by
  have X:0<2-y^2:=by linarith
  have Y:0≤1-b:=sub_nonneg.mpr hb.2
  unfold turnDen
  positivity
theorem turnA_pos {b y:ℝ}(hb:b∈Ioo (0:ℝ) 1)(h:y^2<1):
    0<A b (y^2):=by
  have U:0≤1-y^2:=sub_nonneg.mpr h.le
  have V:1-y^2≤1:=by nlinarith
  have P:(1-y^2)^4≤1:=by simpa using pow_le_pow_left₀ U V _
  have C:b*(1-y^2)^4≤b:=by nlinarith [mul_le_mul_of_nonneg_left P hb.1.le]
  unfold A
  linarith [hb.2]
theorem turn_cont {a y:ℝ}(ha:1<a)(hy:y^2<1):ContinuousAt (turnSlope a) y:=by
  have b:=bval_mem ha
  have A0:=turnA_pos b hy
  have D:=turnDen_pos ⟨b.1.le,b.2.le⟩ hy
  have ap:0<a:=by linarith
  unfold turnSlope A turnDen
  unfold A at A0;unfold turnDen at D
  fun_prop (disch:=positivity)
theorem actual_turn_slope {a y:ℝ}(ha:1<a)(hy:0<y)(h:y^2<1):
    HasDerivAt (fun y=>halfCurve a (y^2)) (turnSlope a y) y:=by
  have t:y^2∈Ioo (0:ℝ) 1:=⟨sq_pos_of_pos hy,h⟩
  have hc:=actual_integrated_curve ha t
  rw [actual_width_kernel ha t] at hc
  apply (hc.comp y (hasDerivAt_pow 2 y)).congr_deriv
  have D:B (bval a) (y^2)=y^2*turnDen (bval a) y:=by unfold B turnDen;ring
  have b:=bval_mem ha
  have A0:=turnA_pos b h
  have D0:=turnDen_pos ⟨b.1.le,b.2.le⟩ h
  unfold kernel turnSlope
  rw [D,sqrt_mul (sq_nonneg y),sqrt_sq hy.le]
  norm_num
  field_simp [hy.ne',show a≠0 by linarith,(sqrt_pos.mpr A0).ne',(sqrt_pos.mpr D0).ne'] <;>ring

theorem actual_turn_join {a y:ℝ}(ha:1<a)(hy:0<y)(h:y^2<1):
    turnCurve a y=halfCurve a (y^2):=by
  have b:=bval_mem ha
  have I:IntegrableOn (kernel (bval a)) (uIcc 0 (y^2)):=by
    have J:=kernel_integrable ⟨b.1.le,b.2.le⟩
    rw [uIcc_of_le (sq_nonneg y),integrableOn_Icc_iff_integrableOn_Ioc]
    exact J.1.mono_set (Ioc_subset_Ioc_right h.le)
  have C:ContinuousOn (halfCurve a) (uIcc 0 (y^2)):=by
    unfold halfCurve
    exact (intervalIntegral.continuousOn_primitive_interval I).div_const _
  have M:MapsTo (fun z:ℝ=>z^2) (Icc 0 y) (uIcc 0 (y^2)):=by
    intro z hz
    rw [uIcc_of_le (sq_nonneg y)]
    exact ⟨sq_nonneg _,pow_le_pow_left₀ hz.1 hz.2 2⟩
  have F:ContinuousOn (fun z=>halfCurve a (z^2)) (Icc 0 y):=
    C.comp (by fun_prop) M
  have G:ContinuousOn (turnSlope a) (Icc 0 y):=by
    intro z hz
    exact (turn_cont ha ((pow_le_pow_left₀ hz.1 hz.2 2).trans_lt h)).continuousWithinAt
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.le F
    (fun z hz=>actual_turn_slope ha hz.1 ((pow_le_pow_left₀ hz.1.le hz.2.le 2).trans_lt h))
    (G.intervalIntegrable_of_Icc hy.le)
  unfold turnCurve
  rw [J]
  simp [halfCurve]
theorem regular_turn_tangent {a:ℝ}(ha:1<a):
    HasDerivAt (fun y=>radius a (y^2)) 0 0 ∧
    HasDerivAt (turnCurve a) (turnSlope a 0) 0 ∧ 0<turnSlope a 0:=by
  have V:=((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_pow 2 (0:ℝ)))
  have J:HasDerivAt (fun y=>radius a (y^2)) 0 0:=by
    convert (hasDerivAt_const (0:ℝ) a).div V (by norm_num) using 1
    · rfl
    · norm_num [radius]
  have b:=bval_mem ha
  have A0:=turnA_pos b (show (0:ℝ)^2<1 by norm_num)
  have D:=turnDen_pos ⟨b.1.le,b.2.le⟩ (show (0:ℝ)^2<1 by norm_num)
  refine ⟨J,?_,?_⟩
  · have M:Measurable (turnSlope a):=by unfold turnSlope turnDen A;fun_prop
    exact intervalIntegral.integral_hasDerivAt_right (IntervalIntegrable.refl :
      IntervalIntegrable (turnSlope a) volume 0 0) M.aestronglyMeasurable.stronglyMeasurableAtFilter
      (turn_cont ha (by norm_num))
  · have δ:0<1-bval a:=sub_pos.mpr b.2
    have ap:0<a:=by linarith
    unfold turnSlope
    positivity
theorem reflected_slope_even(a y:ℝ):turnSlope a (-y)=turnSlope a y:=by simp [turnSlope,turnDen]
#print axioms actual_turn_slope
#print axioms actual_turn_join
#print axioms regular_turn_tangent
end AdS5CFT4.Gauge.SolitonStrip

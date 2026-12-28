import AdS5CFT4.Gauge.HotPointGeodesic
/-! Real turning-point width, actual integrated point curve and
divergence of its boundary separation as the turn approaches the
horizon. All integrals are the actual one-dimensional lengths. -/
noncomputable section
namespace AdS5CFT4.Gauge.HotPoint
open Real Set MeasureTheory Filter
open scoped Interval Topology
theorem gap_lower {a z:ℝ}(ha:1<a)(hz:z∈Ioo (0:ℝ) 1):
    1-1/a^4≤gap a z:=by
  have H:(1-z)^2≤1:=by
    have E:1-z≤1:=by linarith [hz.1]
    simpa using pow_le_pow_left₀ (sub_nonneg.mpr hz.2.le) E 2
  unfold gap
  exact sub_le_sub_left (div_le_div_of_nonneg_right H (by positivity)) _
theorem base_gap_pos {a:ℝ}(ha:1<a):0<1-1/a^4:=by
  have A:1<a^4:=by simpa using pow_lt_pow_left₀ ha (by norm_num:0≤(1:ℝ)) (by decide:4≠0)
  exact sub_pos.mpr ((div_lt_one (by positivity:0<a^4)).2 A)
theorem slope_meas(a:ℝ):Measurable (slope a):=by unfold slope gap;fun_prop
theorem slope_interval {a:ℝ}(ha:1<a):IntervalIntegrable (slope a) volume 0 1:=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num),integrableOn_Ioc_iff_integrableOn_Ioo]
  have A:IntervalIntegrable (fun t:ℝ=>t^(-(1/2):ℝ)) volume 0 1:=intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have B:IntegrableOn (fun t:ℝ=>t^(-(1/2):ℝ)) (Ioo 0 1):=A.1.mono_set Ioo_subset_Ioc_self
  let C:=1/(2*a*sqrt (1-1/a^4))
  have D:IntegrableOn (fun t:ℝ=>C*t^(-(1/2):ℝ)) (Ioo 0 1):=B.const_mul C
  apply D.mono' (slope_meas a).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (slope_pos ha ht).le,Real.rpow_neg ht.1.le,←Real.sqrt_eq_rpow]
  unfold slope C
  have S:sqrt (1-1/a^4)≤sqrt (gap a t):=sqrt_le_sqrt (gap_lower ha ht)
  have P:0<a:=by linarith
  have H:0<sqrt t:=sqrt_pos.mpr ht.1
  have G:0<sqrt (1-1/a^4):=sqrt_pos.mpr (base_gap_pos ha)
  rw [show 1/(2*a*sqrt (1-1/a^4))*(sqrt t)⁻¹=1/(2*a*sqrt t*sqrt (1-1/a^4)) by ring]
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)
def curve(a z:ℝ):ℝ:=∫t in 0..z,slope a t
def width(a:ℝ):ℝ:=2*curve a 1
theorem actual_curve {a z:ℝ}(ha:1<a)(hz:z∈Ioo (0:ℝ) 1):HasDerivAt (curve a) (slope a z) z:=by
  unfold curve
  have I:IntervalIntegrable (slope a) volume 0 z:=(slope_interval ha).mono_set (by
    rw [uIcc_of_le hz.1.le,uIcc_of_le (by norm_num:0≤(1:ℝ))]
    exact Icc_subset_Icc_right hz.2.le)
  have C:ContinuousAt (slope a) z:=by
    unfold slope gap
    have Z:0<z:=hz.1
    have G:0<1-(1-z)^2/a^4:=gap_pos ha hz
    have T:0<a:=by linarith
    fun_prop (disch:=positivity)
  exact intervalIntegral.integral_hasDerivAt_right I (slope_meas a).aestronglyMeasurable.stronglyMeasurableAtFilter C
theorem slope_nonneg(a z:ℝ)(ha:0<a):0≤slope a z:=by unfold slope;positivity
theorem width_nonnegative {a:ℝ}(ha:1<a):0≤width a:=by
  unfold width curve
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) (fun t _=>slope_nonneg _ _ (by linarith)))
theorem near_width_lower {a δ:ℝ}(ha:1<a)(ha2:a≤2)(d0:0<δ)(d1:δ<1)
    (small:1-1/a^4≤δ):
    -Real.log δ/(2*sqrt 3)≤width a:=by
  have I:IntervalIntegrable (slope a) volume δ 1:=(slope_interval ha).mono_set (by
    rw [uIcc_of_le d1.le,uIcc_of_le (by norm_num:0≤(1:ℝ))]
    exact Icc_subset_Icc_left d0.le)
  have Inv:ContinuousOn (fun z:ℝ=>z⁻¹) (Icc δ 1):=by
    apply continuousOn_id.inv₀
    intro z hz
    exact (d0.trans_le hz.1).ne'
  have K:IntervalIntegrable (fun z:ℝ=>(4*sqrt 3)⁻¹*z⁻¹) volume δ 1:=
    (Inv.const_mul _).intervalIntegrable_of_Icc d1.le
  have H(z:ℝ)(hz:z∈Ioo δ 1):(4*sqrt 3)⁻¹*z⁻¹≤slope a z:=by
    have Z:0<z:=d0.trans hz.1
    have R:0<gap a z:=gap_pos ha ⟨Z,hz.2⟩
    have T:gap a z≤3*z:=by
      have B:0≤1-1/a^4:=(base_gap_pos ha).le
      have U:(1-z)^2≤1:=by
        have E:1-z≤1:=by linarith
        simpa using pow_le_pow_left₀ (sub_nonneg.mpr hz.2.le) E 2
      have D:gap a z=2*z-z^2+(1-z)^2*(1-1/a^4):=by unfold gap;ring
      rw [D]
      nlinarith [mul_le_mul_of_nonneg_right U B,sq_nonneg z,hz.1.le]
    have E:=sqrt_le_sqrt T
    rw [sqrt_mul (by norm_num:0≤(3:ℝ))] at E
    unfold slope
    rw [←mul_inv,←one_div]
    apply one_div_le_one_div_of_le
    · positivity
    · have S:0<a:=by linarith
      calc
        _≤2*a*sqrt z*(sqrt 3*sqrt z):=mul_le_mul_of_nonneg_left E (by positivity)
        _=2*a*sqrt 3*(sqrt z)^2:=by ring
        _=2*a*sqrt 3*z:=by rw [sq_sqrt Z.le]
        _≤_:=by nlinarith [mul_le_mul_of_nonneg_right ha2 (mul_nonneg (sqrt_nonneg 3) Z.le)]
  have B:=intervalIntegral.integral_mono_on_of_le_Ioo d1.le K I H
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos d0 (by norm_num),one_div,Real.log_inv] at B
  have J:0≤∫z in (0:ℝ)..δ,slope a z:=intervalIntegral.integral_nonneg d0.le
    (fun z _=>slope_nonneg a z (by linarith))
  have L:IntervalIntegrable (slope a) volume 0 δ:=(slope_interval ha).mono_set (by
    rw [uIcc_of_le d0.le,uIcc_of_le (by norm_num:0≤(1:ℝ))]
    exact Icc_subset_Icc_right d1.le)
  have T:=intervalIntegral.integral_add_adjacent_intervals L I
  unfold width curve
  rw [←T]
  calc
    _=2*((4*sqrt 3)⁻¹*(-Real.log δ)):=by ring
    _≤2*((∫z in (0:ℝ)..δ,slope a z)+∫z in δ..1,slope a z):=by linarith
theorem width_diverges:Tendsto width (𝓝[>] (1:ℝ)) atTop:=by
  apply tendsto_atTop.mpr
  intro M
  let δ:=Real.exp (-2*sqrt 3*(max M 0+1))
  have dp:0<δ:=Real.exp_pos _
  have d1:δ<1:=by
    unfold δ
    rw [Real.exp_lt_one_iff]
    have H:0<sqrt (3:ℝ)*(max M 0+1):=by positivity
    nlinarith
  have C:ContinuousAt (fun a:ℝ=>1-1/a^4) 1:=by fun_prop (disch:=norm_num)
  have E:∀ᶠ a:ℝ in 𝓝[>] 1,1-1/a^4<δ:=by
    have H:Tendsto (fun a:ℝ=>1-1/a^4) (𝓝[>] (1:ℝ)) (𝓝 0):=by
      simpa using C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (1:ℝ)))
    exact H (Iio_mem_nhds dp)
  filter_upwards [E,self_mem_nhdsWithin (s:=Ioi (1:ℝ)),nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num:(1:ℝ)<2))] with a e h h2
  have B:=near_width_lower h h2.le dp d1 e.le
  have R:-Real.log δ/(2*sqrt 3)=max M 0+1:=by
    unfold δ
    rw [Real.log_exp]
    field_simp [show sqrt (3:ℝ)≠0 by positivity]
  rw [R] at B
  linarith [le_max_left M 0]
#print axioms actual_curve
#print axioms near_width_lower
#print axioms width_diverges
end AdS5CFT4.Gauge.HotPoint

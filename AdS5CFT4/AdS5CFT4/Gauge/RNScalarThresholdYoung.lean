import AdS5CFT4.Gauge.RNScalarThresholdCompactBound
/-! True weighted radial Young inequality integrated against the
actual normalized C¹ test and the logarithmic inverse-weight primitive. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar.Threshold
open Real Set MeasureTheory AdS5CFT4.Gauge.RNScalar
open scoped Interval Topology

theorem weighted_young {x d θ:ℝ}(hx:x∈Ioo (0:ℝ) 1)(hp:0<θ):
    2*|d|≤θ*neutralP x*d^2+(1/θ)/(x*(1-x)):=by
  let P:=neutralP x
  have Pp:0<P:=neutralP_pos hx
  have J:2*|d|≤θ*P*d^2+1/(θ*P):=by
    apply (mul_le_mul_iff_right₀ (mul_pos hp Pp)).mp
    calc
      (θ*P)*(2*|d|)=2*(θ*P*|d|):=by ring
      _≤(θ*P*|d|)^2+1:=by nlinarith only [sq_nonneg (θ*P*|d|-1)]
      _=(θ*P)*(θ*P*d^2+1/(θ*P)):=by
        have I:(θ*P)*(1/(θ*P))=1:=by field_simp [(mul_pos hp Pp).ne']
        rw [mul_add,I]
        rw [mul_pow,sq_abs]
        ring
  have U:1/(θ*P)≤(1/θ)/(x*(1-x)):=by
    rw [div_div]
    exact one_div_le_one_div_of_le (mul_pos hp (mul_pos hx.1 (sub_pos.mpr hx.2)))
      (mul_le_mul_of_nonneg_left (neutralP_lower hx) hp.le)
  exact J.trans (add_le_add le_rfl U)

theorem scaled_increment_bound(t:Trial){a b θ:ℝ}(a0:0<a)(ab:a≤b)(b1:b<1)(hp:0<θ):
    2*|normalizedY t b-normalizedY t a|≤θ*kineticRatio t+(logOdds b-logOdds a)/θ:=by
  have C:Continuous neutralP:=by unfold neutralP;fun_prop
  have E:Continuous (fun x:ℝ=>neutralP x*(normalizedD t x)^2):=C.mul ((normalizedD_cont t).pow 2)
  have W:ContinuousOn (fun x:ℝ=>(1/θ)/(x*(1-x))) (Icc a b):=
    continuousOn_const.div (continuous_id.continuousOn.mul (continuousOn_const.sub continuous_id.continuousOn))
      (fun x hx=>mul_ne_zero (a0.trans_le hx.1).ne' (sub_pos.mpr (hx.2.trans_lt b1)).ne')
  have I:IntervalIntegrable (fun x:ℝ=>(1/θ)/(x*(1-x))) volume a b:=by
    rw [←uIcc_of_le ab] at W;exact W.intervalIntegrable
  have IA:IntervalIntegrable (fun x:ℝ=>2*|normalizedD t x|) volume a b:=((normalizedD_cont t).abs.const_mul 2).intervalIntegrable a b
  have IB:IntervalIntegrable (fun x=>θ*(neutralP x*(normalizedD t x)^2)+(1/θ)/(x*(1-x))) volume a b:=
    ((E.intervalIntegrable (μ:=volume) a b).const_mul θ).add I
  have J:=intervalIntegral.integral_mono_on ab IA IB
    (fun x hx=>by
      have H:=weighted_young (d:=normalizedD t x) ⟨a0.trans_le hx.1,hx.2.trans_lt b1⟩ hp
      linarith)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((E.intervalIntegrable (μ:=volume) a b).const_mul θ) I,intervalIntegral.integral_const_mul] at J
  have K:(∫x in a..b,(1/θ)/(x*(1-x)))=(logOdds b-logOdds a)/θ:=by
    simp only [div_eq_mul_inv,one_mul]
    have H:=logOdds_integral a0 ab b1
    simp only [div_eq_mul_inv,one_mul] at H
    rw [intervalIntegral.integral_const_mul,H,mul_comm]
  rw [K] at J
  have L:=intervalIntegral.abs_integral_le_integral_abs (f:=normalizedD t) (μ:=volume) ab
  rw [actual_increment] at L
  have M:=kinetic_segment t a0.le ab b1.le
  have M2:=mul_le_mul_of_nonneg_left M hp.le
  linarith

#print axioms weighted_young
#print axioms scaled_increment_bound
end AdS5CFT4.Gauge.RNScalar.Threshold

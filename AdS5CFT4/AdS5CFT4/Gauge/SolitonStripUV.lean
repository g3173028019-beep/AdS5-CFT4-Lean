import AdS5CFT4.Gauge.SolitonStripArea
/-! A strictly negative connected-minus-disconnected limit for
UV turns. The comparison integral is evaluated by the elementary
log of a square root, independent of any quoted beta-area formula. -/
noncomputable section
namespace AdS5CFT4.Gauge.SolitonStrip
open Real Set MeasureTheory Filter
open scoped Interval Topology
def logPrimitive(t:ℝ):ℝ:=log (1+sqrt (1-(1-t)^4))/2
def logKernel(t:ℝ):ℝ:=(1-t)^3/(sqrt (1-(1-t)^4)*(1+sqrt (1-(1-t)^4)))
theorem fourthGap {t:ℝ}(ht:t∈Ioc (0:ℝ) 1): t≤1-(1-t)^4:=by
  have U:0≤1-t:=sub_nonneg.mpr ht.2
  have V:1-t≤1:=by linarith [ht.1]
  have H:(1-t)^4≤1-t:=by
    calc
      _=(1-t)*(1-t)^3:=by ring
      _≤(1-t)*1:=mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ U V 3) U
      _=_:=by ring
  linarith
theorem logKernel_integrable:IntervalIntegrable logKernel volume 0 1:=by
  have M:Measurable logKernel:=by unfold logKernel;fun_prop
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
  apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp majorant_integrable).mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have U:0≤1-t:=sub_nonneg.mpr ht.2
  have H:0<1-(1-t)^4:=ht.1.trans_le (fourthGap ht)
  have S:0<sqrt (1-(1-t)^4):=sqrt_pos.mpr H
  have P:0≤logKernel t:=by unfold logKernel;positivity
  have Q:(1-t)^3≤1:=by simpa using pow_le_pow_left₀ U (by linarith [ht.1]:1-t≤1) 3
  rw [Real.norm_of_nonneg P,rpow_neg ht.1.le,←sqrt_eq_rpow]
  unfold logKernel
  calc
    _≤1/(sqrt (1-(1-t)^4)*(1+sqrt (1-(1-t)^4))):=div_le_div_of_nonneg_right Q (by positivity)
    _≤1/sqrt t:=one_div_le_one_div_of_le (sqrt_pos.mpr ht.1) (by
      have X:=sqrt_le_sqrt (fourthGap ht)
      nlinarith [sq_nonneg (sqrt (1-(1-t)^4))])
    _=_:=one_div _
theorem log_primitive_jet {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):HasDerivAt logPrimitive (logKernel t) t:=by
  have H:0<1-(1-t)^4:=ht.1.trans_le (fourthGap ⟨ht.1,ht.2.le⟩)
  have X:=((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).pow 4
  have Y:=((X.const_sub 1).sqrt H.ne').const_add 1
  have Z:=((Y.log (by positivity)).div_const 2)
  apply Z.congr_deriv
  unfold logKernel
  norm_num
  field_simp [(sqrt_pos.mpr H).ne',show 1+sqrt (1-(1-t)^4)≠0 by positivity]
  ring
theorem comparison_integral:(∫t in (0:ℝ)..1,logKernel t)=log 2/2:=by
  have C:Continuous logPrimitive:=by
    unfold logPrimitive
    have P:Continuous (fun t:ℝ=>1+sqrt (1-(1-t)^4)):=by fun_prop
    exact (P.log (fun t=>by positivity)).div_const 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one C.continuousOn
     (fun _ ht=>log_primitive_jet ht) logKernel_integrable]
  norm_num [logPrimitive]
theorem ultraviolet_negative:scaledDifference 0<0:=by
  have B:∀t∈Ioo (0:ℝ) 1,excessKernel 0 t≤logKernel t:=by
    intro t ht
    have U:0≤1-t:=sub_nonneg.mpr ht.2.le
    have V:1-t≤1:=by linarith [ht.1]
    have P:(1-t)^6≤(1-t)^4:=pow_le_pow_of_le_one U V (by decide:4≤6)
    have Q:sqrt (1-(1-t)^4)≤sqrt (1-(1-t)^6):=sqrt_le_sqrt (by linarith)
    have Z:0<sqrt (1-(1-t)^4):=sqrt_pos.mpr (ht.1.trans_le (fourthGap ⟨ht.1,ht.2.le⟩))
    unfold excessKernel A B logKernel
    norm_num
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul Q (add_le_add_right Q 1) (by positivity) (by positivity)
  have K:=intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (excess_integrable (show (0:ℝ)∈Icc (0:ℝ) 1 by constructor <;>norm_num)) logKernel_integrable B
  rw [comparison_integral] at K
  have L:=Real.log_lt_sub_one_of_pos (show (0:ℝ)<2 by norm_num) (by norm_num)
  unfold scaledDifference
  norm_num
  linarith
theorem uv_turn_negative_near:∀ᶠ b in 𝓝[>] (0:ℝ),scaledDifference b<0:=by
  have C:=difference_continuous 0 (show (0:ℝ)∈Icc (0:ℝ) 1 by constructor <;>norm_num)
  have D:𝓝[>] (0:ℝ)≤𝓝[Icc (0:ℝ) 1] (0:ℝ):=by
    rw [←nhdsWithin_Ioo_eq_nhdsGT (show (0:ℝ)<1 by norm_num)]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  exact (C.tendsto.mono_left D).eventually (gt_mem_nhds ultraviolet_negative)
#print axioms comparison_integral
#print axioms ultraviolet_negative
#print axioms uv_turn_negative_near
end AdS5CFT4.Gauge.SolitonStrip

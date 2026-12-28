import AdS5CFT4.Gauge.CompactHyperBFDynamicMeasure
/-! Actual integrability and negativity of finite Lorentzian kinetic
norm trials for every compact hyperbolic cold nonextremal bolt.
Use genuine real powers on (0,1), not a formal divergent static
norm. This is a weighted quadratic form, not yet a global
self-adjoint spectral-domain or QNM construction. -/
noncomputable section
namespace AdS5CFT4.Gauge.CompactHyperBF
open Real Set MeasureTheory
open scoped Interval Topology
open AdS5CFT4.Localization.ReplicaBlackHole (mass)
def μ:=volume.restrict (Ioo (0:ℝ) 1)
theorem power_integrable {a:ℝ}(ha:-1<a):Integrable (fun t:ℝ=>t^a) μ:=
  (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr ha
theorem power_integral {a:ℝ}(ha:-1<a):
    (∫t:ℝ,t^a ∂μ)=1/(a+1):=by
  unfold μ
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl ha),one_rpow,zero_rpow (by linarith : a+1≠0),sub_zero]
theorem gradient_bound {h s t:ℝ}(hh:0<h)(he:0<A h)(hc:h<1)(hs:0<s)(ht:t∈Ioo (0:ℝ) 1):
    0≤grad h s t ∧ grad h s t≤2*s^2*t^(2*s-1):=by
  have hb:0<B h:=by unfold B;nlinarith [pow_lt_pow_left₀ hc hh.le (by decide:2≠0)]
  have X:0<A h+B h*t:=by positivity [ht.1]
  have C:A h+B h*t≤h^2:=by
    have E:=mul_le_mul_of_nonneg_left ht.2.le hb.le
    unfold A B at *;nlinarith
  have N:0≤1-t:=by linarith [ht.2]
  have E:(1-t)*(A h+B h*t)≤h^2:=by
    rw [mul_comm]
    exact (mul_le_of_le_one_right X.le (by linarith [ht.1])).trans C
  unfold grad
  constructor
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) N) X.le) (rpow_nonneg ht.1.le _)
  · have P:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left E (by positivity:0≤2*s^2/h^2))
      (rpow_nonneg ht.1.le (2*s-1))
    have Z:2*s^2/h^2*h^2=2*s^2:=by field_simp [hh.ne']
    rw [Z] at P
    simpa only [mul_assoc] using P
theorem time_bound {h s t:ℝ}(hh:0<h)(he:0<A h)(hc:h<1)(ht:t∈Ioo (0:ℝ) 1):
    0<timeNorm h s t ∧ timeNorm h s t≤(1/(2*A h))*t^(2*s-1):=by
  have hb:0<B h:=by unfold B;nlinarith [pow_lt_pow_left₀ hc hh.le (by decide:2≠0)]
  have C:A h≤A h+B h*t:=le_add_of_nonneg_right (mul_nonneg hb.le ht.1.le)
  unfold timeNorm
  constructor
  · positivity [ht.1]
  · rw [one_div,mul_comm (_⁻¹),←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (rpow_nonneg ht.1.le _) (by positivity) (by linarith)
theorem grad_integrable {h s:ℝ}(hh:0<h)(he:0<A h)(hc:h<1)(hs:0<s):Integrable (grad h s) μ:=by
  apply ((power_integrable (a:=2*s-1) (by linarith)).const_mul (2*s^2)).mono'
    ((by unfold grad;fun_prop : Measurable (grad h s))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  obtain ⟨G,M⟩:=gradient_bound hh he hc hs ht
  rwa [Real.norm_eq_abs,abs_of_nonneg G]
theorem time_integrable {h s:ℝ}(hh:0<h)(he:0<A h)(hc:h<1)(hs:0<s):Integrable (timeNorm h s) μ:=by
  apply ((power_integrable (a:=2*s-1) (by linarith)).const_mul (1/(2*A h))).mono'
    ((by unfold timeNorm;fun_prop : Measurable (timeNorm h s))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  obtain ⟨G,M⟩:=time_bound hh he hc (s:=s) ht
  rwa [Real.norm_eq_abs,abs_of_nonneg G.le]
theorem actual_positive_time_norm {h s:ℝ}(hh:0<h)(he:0<A h)(hc:h<1)(hs:0<s):
    0<(∫t,timeNorm h s t ∂μ):=by
  have I:=time_integrable hh he hc hs
  apply (integral_pos_iff_support_of_nonneg_ae _ I).mpr
  · have S:Ioo (0:ℝ) 1⊆Function.support (timeNorm h s):=fun t ht=>(time_bound hh he hc (s:=s) ht).1.ne'
    have P:0<μ (Ioo (0:ℝ) 1):=by unfold μ;rw [Measure.restrict_apply measurableSet_Ioo,inter_self,Real.volume_Ioo];norm_num
    exact P.trans_le (measure_mono S)
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    exact (time_bound hh he hc (s:=s) ht).1.le
theorem actual_gradient_integral_bound {h s:ℝ}(hh:0<h)(he:0<A h)(hc:h<1)(hs:0<s):
    (∫t,grad h s t∂μ)≤s:=by
  have Z:(∫t:ℝ,2*s^2*t^(2*s-1) ∂μ)=s:=by
    rw [integral_const_mul,power_integral (by linarith)]
    field_simp [hs.ne'] <;>ring
  calc
    _ ≤ ∫t:ℝ,2*s^2*t^(2*s-1) ∂μ := by
      apply integral_mono_ae (grad_integrable hh he hc hs) ((power_integrable (a:=2*s-1) (by linarith)).const_mul _)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
      exact (gradient_bound hh he hc hs ht).2
    _=s:=Z
theorem potential_identity(h s:ℝ):potential h s=ᵐ[μ] fun t=>2*mass h/h^4*(t^(2*s)-t^(2*s+1)):=by
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
  unfold potential
  rw [rpow_add ht.1,rpow_one]
  ring
theorem potential_integrable(h:ℝ){s:ℝ}(hs:0<s):Integrable (potential h s) μ:=by
  apply Integrable.congr (((power_integrable (a:=2*s) (by linarith)).sub
    (power_integrable (a:=2*s+1) (by linarith))).const_mul (2*mass h/h^4))
  exact (potential_identity h s).symm
theorem actual_potential_integral(h:ℝ){s:ℝ}(hs:0<s):
    (∫t,potential h s t∂μ)= (2*mass h/h^4)/((2*s+1)*(2*s+2)):=by
  rw [integral_congr_ae (potential_identity h s),integral_const_mul,
    integral_sub (power_integrable (by linarith)) (power_integrable (by linarith)),
    power_integral (by linarith),power_integral (by linarith)]
  field_simp [show 2*s+1≠0 by positivity,show 2*s+2≠0 by positivity]
  ring
def δ(h:ℝ):ℝ:=1/h^2-1
def exponent(h:ℝ):ℝ:=δ h/4
theorem δ_range {h:ℝ}(hh:0<h)(he:0<A h)(hc:h<1):0<δ h∧δ h<1:=by
  unfold δ A at *
  constructor
  · apply sub_pos.mpr
    apply (lt_div_iff₀ (sq_pos_of_pos hh)).mpr
    nlinarith [pow_lt_pow_left₀ hc hh.le (by decide:2≠0)]
  · have E:1/h^2<2:=(div_lt_iff₀ (sq_pos_of_pos hh)).mpr (by linarith)
    linarith
theorem actual_negative_weighted_form {h:ℝ}(hh:0<h)(he:0<A h)(hc:h<1):
    let s:=exponent h
    0<s ∧ Integrable (timeNorm h s) μ ∧ 0<(∫t,timeNorm h s t∂μ) ∧
      Integrable (fun t=>grad h s t+potential h s t) μ ∧
      (∫t,grad h s t+potential h s t ∂μ)<0:=by
  let s:=exponent h
  have D:=δ_range hh he hc
  have hs:0<s:=by unfold s exponent;exact div_pos D.1 (by norm_num)
  have s1:s≤1/4:=by unfold s exponent;linarith [D.2]
  have C:(2*s+1)*(2*s+2)≤4:=by
    have E:=mul_le_mul (show 2*s+1≤3/2 by linarith) (show 2*s+2≤5/2 by linarith)
      (by positivity:0≤2*s+2) (by norm_num:0≤(3:ℝ)/2)
    linarith
  have P:0<(2*s+1)*(2*s+2):=by positivity
  refine ⟨hs,time_integrable hh he hc hs,actual_positive_time_norm hh he hc hs,
    (grad_integrable hh he hc hs).add (potential_integrable h hs),?_⟩
  rw [integral_add (grad_integrable hh he hc hs) (potential_integrable h hs),
    actual_potential_integral h hs]
  have E:2*mass h/h^4= -2*δ h:=by unfold mass δ;field_simp [hh.ne'] <;>ring
  rw [E]
  have M: -2*δ h/((2*s+1)*(2*s+2))≤ -δ h/2:=by
    apply (div_le_iff₀ P).mpr
    have X:=mul_le_mul_of_nonpos_left C (show -(δ h)/2≤0 by linarith [D.1])
    linarith
  have G:=actual_gradient_integral_bound hh he hc hs
  have SS:s=δ h/4:=rfl
  linarith
#print axioms actual_positive_time_norm
#print axioms actual_gradient_integral_bound
#print axioms actual_potential_integral
#print axioms actual_negative_weighted_form
end AdS5CFT4.Gauge.CompactHyperBF

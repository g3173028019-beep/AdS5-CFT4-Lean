import AdS5CFT4.Perturbative.GKPWithJLongCharges
/-! Genuine generalized long-string scaling at arbitrary limiting
ν/κ₀=ℓ. Classical charges are measured on the actual finite folded
configuration; the logarithm and square-root scaling follow
from the q→∞ limit and cancellation of the two large charges. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.WithJ
open Real Filter Set
open scoped Topology

def scaling(ℓ:ℝ):ℝ:=√(1+ℓ^2)
theorem scaling_pos(ℓ:ℝ):0<scaling ℓ:=sqrt_pos.mpr (by positivity)

theorem kRatio_limit(ν:ℝ→ℝ)(ℓ:ℝ)(H:Tendsto (fun q=>ν q/kappa q) atTop (𝓝 ℓ)):
    Tendsto (fun q=>kRatio (ν q) q) atTop (𝓝 (scaling ℓ)):=by
  have L:=((H.pow 2).const_add 1).sqrt
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  exact (kRatio_eq (ν q) hq).symm

theorem wRatio_limit(ν:ℝ→ℝ)(ℓ:ℝ)(H:Tendsto (fun q=>ν q/kappa q) atTop (𝓝 ℓ)):
    Tendsto (fun q=>wRatio (ν q) q) atTop (𝓝 (scaling ℓ)):=by
  have V:=((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2)
  have L:=(((H.pow 2).const_add 1).add V).sqrt
  simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
  rw [wRatio_eq (ν q) hq]
  congr 1
  ring

theorem scaling_spin(ν:ℝ→ℝ)(ℓ T t:ℝ)(H:Tendsto (fun q=>ν q/kappa q) atTop (𝓝 ℓ)):
    Tendsto (fun q=>spinN T (ν q) q t/q^2) atTop (𝓝 ((2*T/π)*scaling ℓ)):=by
  have L:=((wRatio_limit ν ℓ H).mul I2_limit).const_mul (2*T/π)
  simp only [mul_one] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with q Q
  rw [(measured_long_charges T (ν q) Q t).2.1]
  ring

theorem scaling_log_spin(ν:ℝ→ℝ)(ℓ T t:ℝ)(TP:0<T)
    (H:Tendsto (fun q=>ν q/kappa q) atTop (𝓝 ℓ)):
    Tendsto (fun q=>log (spinN T (ν q) q t)/log q) atTop (𝓝 2):=by
  have P:0<(2*T/π)*scaling ℓ:=mul_pos (by positivity) (scaling_pos ℓ)
  have L:=scaling_spin ν ℓ T t H
  have F:=((Real.continuousAt_log P.ne').tendsto.comp L).mul
    (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have G:=(tendsto_const_nhds (x:=(2:ℝ))).add F
  simp only [mul_zero,add_zero] at G
  apply G.congr'
  filter_upwards [L.eventually_const_lt P,eventually_gt_atTop (1:ℝ)] with q h hq
  have Q:0<q:=lt_trans zero_lt_one hq
  have S:0<spinN T (ν q) q t:=(div_pos_iff_of_pos_right (sq_pos_of_pos Q)).mp h
  dsimp only [Function.comp_def]
  rw [Real.log_div S.ne' (pow_ne_zero _ Q.ne'),Real.log_pow]
  field_simp [(Real.log_pos hq).ne']
  ring

theorem scaling_energy_minus(ν:ℝ→ℝ)(ℓ T t:ℝ)
    (H:Tendsto (fun q=>ν q/kappa q) atTop (𝓝 ℓ)):
    Tendsto (fun q=>(energyN T (ν q) q t-spinN T (ν q) q t)/log q)
      atTop (𝓝 ((2*T/π)*scaling ℓ)):=by
  have P:scaling ℓ+scaling ℓ≠0:=by positivity [scaling_pos ℓ]
  have U:=((wRatio_limit ν ℓ H).add (kRatio_limit ν ℓ H)).inv₀ P
  have C:=((I2_limit.mul U).mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop))
  have L:=(((kRatio_limit ν ℓ H).mul I0_limit).sub C).const_mul (2*T/π)
  simp only [mul_one,mul_zero,sub_zero] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with q hq
  have Q:0<q:=lt_trans zero_lt_one hq
  obtain ⟨E,S,_⟩:=measured_long_charges T (ν q) Q t
  have qs:(wRatio (ν q) q-kRatio (ν q) q)*(wRatio (ν q) q+kRatio (ν q) q)=1/q^2:=by
    linear_combination wRatio_sq (ν q) Q-kRatio_sq (ν q) Q
  have b:wRatio (ν q) q+kRatio (ν q) q≠0:=by positivity [wRatio_pos (ν q) Q,kRatio_pos (ν q) Q]
  rw [E,S]
  dsimp only [Function.comp_def]
  field_simp [b,Q.ne',(Real.log_pos hq).ne',Real.pi_ne_zero] at qs ⊢
  linear_combination (norm:=ring) T*I2 q*qs

theorem scaling_charge(ν:ℝ→ℝ)(ℓ T t:ℝ)
    (H:Tendsto (fun q=>ν q/kappa q) atTop (𝓝 ℓ)):
    Tendsto (fun q=>chargeN T (ν q) q t/log q) atTop (𝓝 ((2*T/π)*ℓ)):=by
  have L:=(H.mul (I0_limit.const_mul (2/π))).const_mul T
  have E: T*(ℓ*(2/π*1))=(2*T/π)*ℓ:=by ring
  rw [E] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with q hq
  have Q:0<q:=lt_trans zero_lt_one hq
  rw [(measured_long_charges T (ν q) Q t).2.2]
  change T*(ν q/kappa q*(2/π*(I0 q/log q)))=_
  rw [show 2/π*(I0 q/log q)=kappa q/log q by rw [kappa];ring]
  field_simp [(kappa_pos Q).ne',(Real.log_pos hq).ne']

theorem generalized_scaling(ν:ℝ→ℝ)(ℓ T t:ℝ)(TP:0<T)
    (H:Tendsto (fun q=>ν q/kappa q) atTop (𝓝 ℓ)):
    Tendsto (fun q=>(energyN T (ν q) q t-spinN T (ν q) q t)/log (spinN T (ν q) q t))
      atTop (𝓝 ((T/π)*scaling ℓ)) ∧
    Tendsto (fun q=>chargeN T (ν q) q t/log (spinN T (ν q) q t))
      atTop (𝓝 ((T/π)*ℓ)) ∧
    Tendsto (fun q=>(energyN T (ν q) q t-spinN T (ν q) q t-chargeN T (ν q) q t)/
      log (spinN T (ν q) q t)) atTop (𝓝 ((T/π)*(scaling ℓ-ℓ))):=by
  have L:=scaling_log_spin ν ℓ T t TP H
  have A: Tendsto (fun q=>(energyN T (ν q) q t-spinN T (ν q) q t)/log (spinN T (ν q) q t))
      atTop (𝓝 ((T/π)*scaling ℓ)):=by
    have E:=(scaling_energy_minus ν ℓ T t H).div L (by norm_num)
    rw [show (2*T/π*scaling ℓ)/2=T/π*scaling ℓ by ring] at E
    apply E.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with q hq
    exact div_div_div_cancel_right₀ (Real.log_pos hq).ne' _ _
  have B:Tendsto (fun q=>chargeN T (ν q) q t/log (spinN T (ν q) q t))
      atTop (𝓝 ((T/π)*ℓ)):=by
    have E:=(scaling_charge ν ℓ T t H).div L (by norm_num)
    rw [show (2*T/π*ℓ)/2=T/π*ℓ by ring] at E
    apply E.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with q hq
    exact div_div_div_cancel_right₀ (Real.log_pos hq).ne' _ _
  refine ⟨A,B,?_⟩
  have E:=A.sub B
  rw [←mul_sub] at E
  apply E.congr
  intro q
  ring

#print axioms generalized_scaling
end AdS5CFT4.Perturbative.GKP.WithJ

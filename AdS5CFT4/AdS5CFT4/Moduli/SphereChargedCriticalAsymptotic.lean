import AdS5CFT4.Moduli.SphereChargedRootLimit
/-! True leading near-Bose asymptotic of the ordinary free
large-N critical curve. With b_H=β_H/(2L),
b_H(1−χ)e^{2b_H}→8, not merely a qualitative vanishing
temperature, and L T_H log(1/(1−χ))→1. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedLetters
open Real Filter Set
open scoped Topology

def rootGap(χ:ℝ):ℝ:=2*criticalB χ*(1-χ)
def criticalScale(χ:ℝ):ℝ:=criticalB χ*(1-χ)*exp (2*criticalB χ)
def criticalTemperature(L χ:ℝ):ℝ:=1/(2*L*criticalB χ)

theorem rootGap_positive{χ:ℝ}(h:χ∈Ioo (0:ℝ) 1):0 < rootGap χ:=by
  have C:|χ|<1:=by simpa [abs_of_pos h.1] using h.2
  have B:=criticalB_spec C
  unfold rootGap
  exact mul_pos (mul_pos (by norm_num) B.1) (sub_pos.mpr h.2)
theorem rootGap_exp(χ:ℝ):exp (-rootGap χ)=sRoot χ:=by unfold rootGap sRoot sBoltz;congr 1;ring
theorem rootGap_limit:Tendsto rootGap (𝓝[<] (1:ℝ)) (𝓝[>] 0):=by
  have L: Tendsto (fun χ=>-log (sRoot χ)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    simpa using ((continuousAt_log one_ne_zero).tendsto.comp sRoot_limit).neg
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply L.congr'
    exact Eventually.of_forall (fun χ=>by dsimp;rw [←rootGap_exp,log_exp,neg_neg])
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1)] with χ h
    exact rootGap_positive h

theorem elementary_gap_derivative:
    Tendsto (fun x:ℝ=>(1-exp (-x))/x) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have D:HasDerivAt (fun x:ℝ=>1-exp (-x)) 1 0:=by
    convert (((hasDerivAt_id' (0:ℝ)).neg).exp).const_sub 1 using 1 <;>norm_num
  have H:=D.tendsto_slope_zero_right
  simpa [div_eq_mul_inv,mul_comm] using H

theorem root_gap_linearized:
    Tendsto (fun χ=>(1-sRoot χ)/rootGap χ) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  have L:=elementary_gap_derivative.comp rootGap_limit
  apply L.congr'
  exact Eventually.of_forall (fun χ=>by simp [Function.comp_def,rootGap_exp])

theorem true_critical_asymptotic:
    Tendsto criticalScale (𝓝[<] (1:ℝ)) (𝓝 8):=by
  have H: Tendsto (fun χ=>((1-sRoot χ)/aRoot χ)/((1-sRoot χ)/rootGap χ)/2) (𝓝[<] (1:ℝ)) (𝓝 8):=by
    convert (true_root_gap_ratio.div root_gap_linearized one_ne_zero).div_const 2 using 1 <;>norm_num
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1)] with χ h
  have R:=rootGap_positive h
  have A:0 < aRoot χ:=(aRoot_range h).1
  have S:0<1-sRoot χ:=sub_pos.mpr (sRoot_range h).2
  unfold criticalScale
  have E:((1-sRoot χ)/aRoot χ)/((1-sRoot χ)/rootGap χ)/2=rootGap χ/(2*aRoot χ):=by
    field_simp [R.ne',A.ne',S.ne'] <;>ring
  rw [E]
  unfold rootGap aRoot aBoltz
  rw [show -2*criticalB χ=-(2*criticalB χ) by ring,exp_neg]
  field_simp [(exp_pos (2*criticalB χ)).ne'] <;>ring

theorem actual_critical_temperature_asymptotic{L:ℝ}(Lp:0<L):
    Tendsto (fun χ=>L*criticalTemperature L χ*(-log (1-χ))) (𝓝[<] (1:ℝ)) (𝓝 1):=by
  have LG:Tendsto (fun χ=>log (criticalScale χ)) (𝓝[<] (1:ℝ)) (𝓝 (log 8)):=
    (continuousAt_log (by norm_num: (8:ℝ)≠0)).tendsto.comp true_critical_asymptotic
  have A:=LG.div_atTop critical_curve_Bose_limit
  have B:Tendsto (fun χ=>log (criticalB χ)/criticalB χ) (𝓝[<] (1:ℝ)) (𝓝 0):=by
    have H:Tendsto (fun b:ℝ=>log b/b) atTop (𝓝 0):=by
      simpa using tendsto_pow_log_div_mul_add_atTop (1:ℝ) 0 1 one_ne_zero
    exact H.comp critical_curve_Bose_limit
  have H:Tendsto (fun χ=>(2+log (criticalB χ)/criticalB χ-log (criticalScale χ)/criticalB χ)/2)
      (𝓝[<] (1:ℝ)) (𝓝 1):=by
    simpa using ((B.const_add 2).sub A).div_const 2
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1)] with χ h
  have C:|χ|<1:=by simpa [abs_of_pos h.1] using h.2
  have Bp:0<criticalB χ:=(criticalB_spec C).1
  have D:0<1-χ:=sub_pos.mpr h.2
  unfold criticalTemperature criticalScale
  rw [log_mul (mul_pos Bp D).ne' (exp_pos _).ne',log_mul Bp.ne' D.ne',log_exp]
  field_simp [Lp.ne',Bp.ne'] <;>ring

#print axioms true_critical_asymptotic
#print axioms actual_critical_temperature_asymptotic
end AdS5CFT4.Moduli.ChargedLetters

import AdS5CFT4.Protected.BoundaryPhotonLimits
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Quantitative unit-source approach. The actual profile
I₀(a) approaches 1 fast enough to multiply the divergent UV
logarithm; this cannot be inferred from its pointwise limit alone.
Bound 1−e^(−x)≤√x and integrate independently measured Γ(1/2). -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryPhoton
open Real MeasureTheory Set Filter
open scoped Topology
lemma exp_loss_sqrt{x:ℝ}(hx:0≤x):1-exp (-x)≤sqrt x:=by
  have H:1-exp (-x)≤x:=by linarith [Real.add_one_le_exp (-x)]
  by_cases h:x≤1
  · have E:x≤sqrt x:=by
      have S:=sq_sqrt hx
      have Q:sqrt x≤1:=by simpa using Real.sqrt_le_sqrt h
      nlinarith [mul_nonneg (sqrt_nonneg x) (sub_nonneg.mpr Q)]
    exact le_trans H E
  · have Q:1≤sqrt x:=by simpa using Real.sqrt_le_sqrt (le_of_not_ge h)
    linarith [(exp_pos (-x)).le]
lemma loss_integrable(a:ℝ)(ha:0<a):Integrable (fun s:ℝ=>exp (-s)-density 0 a s) ray:=(integrableOn_exp_neg_Ioi 0).sub (actual_moment_L1 0 ha)
lemma actual_loss(a:ℝ)(ha:0<a):(∫s,exp (-s)-density 0 a s ∂ray)=1-moment 0 a:=by
  rw [integral_sub (integrableOn_exp_neg_Ioi 0) (actual_moment_L1 0 ha),integral_exp_neg_Ioi_zero,moment]
lemma loss_point(a s:ℝ)(ha:0<a)(hs:0<s):
    0≤exp (-s)-density 0 a s ∧ exp (-s)-density 0 a s≤sqrt a*(exp (-s)*s^(-1/2:ℝ)):=by
  unfold density
  rw [pow_zero,div_one,show -s-a/s= -s+ -(a/s) by ring,exp_add]
  have E:exp (-s)-exp (-s)*exp (-(a/s))=exp (-s)*(1-exp (-(a/s))):=by ring
  rw [E]
  have H:exp (-(a/s))≤1:=by rw [←exp_zero];exact exp_le_exp.mpr (neg_nonpos.mpr (div_nonneg ha.le hs.le))
  constructor
  · exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr H)
  · have J:=exp_loss_sqrt (div_nonneg ha.le hs.le)
    calc _≤exp (-s)*sqrt (a/s):=mul_le_mul_of_nonneg_left J (exp_pos _).le
         _=_:=by rw [sqrt_div ha.le,show sqrt s=s^(1/2:ℝ) from sqrt_eq_rpow s,show (-1/2:ℝ)=-(1/2) by norm_num,Real.rpow_neg hs.le];ring
lemma loss_major_L1:Integrable (fun s:ℝ=>exp (-s)*s^(-1/2:ℝ)) ray:=by
  have H:=Real.GammaIntegral_convergent (show (0:ℝ)<1/2 by norm_num)
  rw [show (1/2:ℝ)-1= -1/2 by norm_num] at H
  exact H

theorem actual_source_loss(a:ℝ)(ha:0<a):0≤1-moment 0 a ∧ 1-moment 0 a≤sqrt a*Real.Gamma (1/2):=by
  rw [←actual_loss a ha]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs using (loss_point a s ha hs).1
  · rw [Real.Gamma_eq_integral (show (0:ℝ)<1/2 by norm_num),show (1/2:ℝ)-1= -1/2 by norm_num,←integral_const_mul]
    apply integral_mono_ae (loss_integrable a ha) (loss_major_L1.const_mul _)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs using (loss_point a s ha hs).2

theorem actual_log_source_loss:Tendsto (fun a:ℝ=>(1-moment 0 a)*log a) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have H:=tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1/2 by norm_num)
  have X:=H.norm.const_mul (Real.Gamma (1/2))
  have Y:Tendsto (fun a:ℝ=>Real.Gamma (1/2)*‖log a*a^(1/2:ℝ)‖) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using X
  have B:Tendsto (fun a:ℝ=>sqrt a*Real.Gamma (1/2)*‖log a‖) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply Y.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a ha
    rw [norm_mul,Real.sqrt_eq_rpow,Real.norm_eq_abs (a^(1/2:ℝ)),abs_of_nonneg (Real.rpow_nonneg ha.le _)]
    ring
  apply squeeze_zero' (Eventually.of_forall fun a=>norm_nonneg _) ?_ B
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with a ha
  rw [norm_mul,Real.norm_eq_abs (1-moment 0 a),abs_of_nonneg (actual_source_loss a ha).1]
  exact mul_le_mul_of_nonneg_right (actual_source_loss a ha).2 (norm_nonneg _)
#print axioms actual_source_loss
#print axioms actual_log_source_loss
end AdS5CFT4.Protected.BoundaryPhoton
